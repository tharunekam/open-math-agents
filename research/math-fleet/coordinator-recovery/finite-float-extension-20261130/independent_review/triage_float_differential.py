#!/usr/bin/env python3
"""Bounded independent oracle comparison; no network, source edits or remote writes."""
import argparse
import copy
from decimal import Decimal, localcontext
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import random
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
COORD = HERE.parents[1]
OLD = COORD / 'review'
ORACLE = OLD / 'fixtures/reference_coordination.py'
ORACLE_SHA = 'd21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0'

def sha(data): return hashlib.sha256(data).hexdigest()
def bits(x): return struct.pack('>d',x).hex()
def frombits(i): return struct.unpack('>d',i.to_bytes(8,'big'))[0]

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--adapter',type=Path,default=HERE.parent/'coordinator_worker.js')
    ap.add_argument('--result',type=Path,default=HERE/'TRIAGE_DIFFERENTIAL_RESULT.json')
    args=ap.parse_args()
    assert sha(ORACLE.read_bytes())==ORACLE_SHA
    spec=importlib.util.spec_from_file_location('unchanged_coordination_oracle',ORACLE)
    c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
    cases=json.loads((OLD/'fixtures/cases.json').read_text())
    golden=json.loads((OLD/'fixtures/python-golden.json').read_text())
    original_count=len(cases)
    changed=[]
    for case,expect in zip(cases,golden,strict=True):
        if case['id']=='reject_fractional_retained_evidence':
            expect['expect']='accept'
            expect['value']=c.plan(json.loads(case['raw']),case['action'],case['blob'],case['head'])
            changed.append(case['id'])
    assert changed==['reject_fractional_retained_evidence']

    tokens=[];seen=set();classes={}
    def add(token,category):
        if token not in seen:
            seen.add(token);tokens.append(token)
            classes[category]=classes.get(category,0)+1
    # Adjacent representable values at every non-integral binary exponent, plus
    # mantissa midpoint transitions. Both signs are deterministic, not a search.
    fs=[0,1,2,3,(1<<51)-1,1<<51,(1<<52)-2,(1<<52)-1]
    for exponent in range(1075):
        for fraction in fs:
            u=(exponent<<52)|fraction
            for sign in [0,1<<63]:
                x=frombits(u|sign)
                if math.isfinite(x) and not x.is_integer():
                    add(repr(x),'binary_exponent_boundaries')
    for exponent in range(-323,16):
        x=float('1e'+str(exponent))
        for y in [math.nextafter(x,0),x,math.nextafter(x,math.inf)]:
            if math.isfinite(y) and not y.is_integer():
                add(repr(y),'decimal_power_boundaries');add(repr(-y),'decimal_power_boundaries')
    rng=random.Random(0xC001D1A6)
    for _ in range(2048):
        u=rng.randrange(0,1075)<<52|rng.getrandbits(52)|rng.getrandbits(1)<<63
        x=frombits(u)
        if math.isfinite(x) and not x.is_integer():add(repr(x),'seeded_mantissas')
    # Exact decimal spellings of binary midpoints exercise parsing tie-to-even,
    # including the normal/subnormal boundary and the last half-integer binade.
    midpoint_bits=[0,1,2,3,(1<<52)-2,(1<<52)-1,1<<52,(1022<<52),
                   (1023<<52),(1023<<52)+1,(1074<<52)-1,(1074<<52)]
    with localcontext() as ctx:
        ctx.prec=1200
        for u in midpoint_bits:
            a=Decimal.from_float(frombits(u));b=Decimal.from_float(frombits(u+1))
            midpoint=(a+b)/2
            for v in [midpoint,-midpoint]:add(format(v,'f'),'exact_binary_halfway')
            epsilon=Decimal(1).scaleb(midpoint.adjusted()-1100)
            for v in [midpoint-epsilon,midpoint+epsilon]:add(format(v,'f'),'halfway_neighbours')
    for token in ['1.5','1.50000000000000000000001','0.00001','1E-5','1e-05','-9.9e-100',
        '0.0','-0.0','0e1','-0e-5','1.0','-2.0','1e0','1.00000000000000001',
        '1e16','1e308','1e309','-1e309','1e-4000','-1e-4000','9007199254740992',
        '9007199254740991','-9007199254740991','0','-0','1.','1.e2','1e','1e+',
        '01.2','+1.2','.5','NaN','Infinity','-Infinity','0x1.2','1_000.5']:
        add(token,'literal_domain')
    numeric_expected=[]
    for token in tokens:
        try:
            v=json.loads(token)
            ok=(type(v) is int and abs(v)<=9007199254740991 or
                type(v) is float and math.isfinite(v) and not v.is_integer())
            numeric_expected.append({'ok':ok,'content':c.content(v) if ok else None,'bits':bits(float(v)) if ok else None})
        except (ValueError,OverflowError):numeric_expected.append({'ok':False})

    def put(case,value=None,reject=False):
        cases.append(case);golden.append({'id':case['id'],'expect':'reject' if reject else 'accept','value':value})
    head='c'*40;now='2026-11-30T03:20:00.123456Z'
    state=c.initial_state(now,ready=True)
    state['upstream_repository']='tharunekam/open-math-agents'
    state['metadata']={'values':[0.1,1.2345678901234567,5e-324,2.225073858507201e-308,
      1e-5,0.0001,4503599627370495.5,-0.1,-5e-324],
      '\U00010000':[1.1],'\ue000':1.2,'2':2.2,'10':10.1,'__proto__':{'value':1.5}}
    def action(op='acquire',**kw):return {'op':op,'now':now,'worker':'w03','run_id':'float-independent',**kw}
    def plan_case(name,state,act,reject=False,raw=None):
        raw=c.content(state) if raw is None else raw
        b=c.git_blob_sha(raw)
        try:expect=c.plan(json.loads(raw),json.loads(act) if isinstance(act,str) else act,b,head)
        except Exception:expect=None;reject=True
        put({'id':name,'method':'plan','raw':raw,'action':act,'blob':b,'head':head},expect,reject)
        return expect
    p=plan_case('float_acquire',state,action())
    acquired=p['proposed_state']
    for op in ['heartbeat','finish']:
        plan_case('float_'+op,acquired,action(op,worker_generation=1,reason=1.5))
        plan_case('float_raw_action_'+op,acquired,json.dumps(action(op,worker_generation=1,reason=1.5)))
    plan_case('float_same_run',acquired,action())
    plan_case('float_busy',acquired,action(run_id='other'))
    for name,value in [('metadata',state['metadata']),('full_state',state)]:
        put({'id':'float_content_'+name,'method':'content','input':value},c.content(value))
        put({'id':'float_digest_'+name,'method':'digest','input':value},c.digest(value))
        put({'id':'float_blob_'+name,'method':'gitBlobSHA','input':c.content(value)},c.git_blob_sha(c.content(value)))
    raw=c.content(state);b=c.git_blob_sha(raw)
    valid=c.verify_proposal(p,state,b,head)
    put({'id':'float_verify_object','method':'verifyProposal','raw':raw,'proposal':p,'blob':b,'head':head},valid)
    put({'id':'float_verify_raw','method':'verifyProposal','raw':raw,'proposal':c.content(p),'blob':b,'head':head},valid)
    for name,mutate in [
       ('float_field',lambda q:q['proposed_state']['metadata']['values'].__setitem__(0,math.nextafter(0.1,math.inf))),
       ('changed_content',lambda q:q.update(proposed_content=q['proposed_content'].replace('0.1,','0.10000000000000002,',1))),
       ('changed_requirement',lambda q:q['requires'].update(state_revision=0.5)),
       ('changed_fence',lambda q:q['action'].update(worker_generation=0.5)),
       ('changed_protocol',lambda q:q.update(protocol='float support skips CAS'))]:
        q=copy.deepcopy(p);mutate(q)
        put({'id':'float_reject_tamper_'+name,'method':'verifyProposal','raw':raw,'proposal':q,'blob':b,'head':head},reject=True)
    put({'id':'float_reject_new_head','method':'verifyProposal','raw':raw,'proposal':p,'blob':b,'head':'d'*40},reject=True)
    put({'id':'float_reject_raw_blob','method':'verifyProposal','raw':raw+' ','proposal':p,'blob':b,'head':head},reject=True)
    for field in ['schema_version','revision']:
        bad=copy.deepcopy(state);bad[field]=1.5;plan_case('float_reject_'+field,bad,action(),True)
    for field in ['generation','worker_generation']:
        bad=copy.deepcopy(acquired)
        if field=='generation':bad['workers']['w03'][field]=1.5
        else:bad['workers']['w03']['lease'][field]=1.5
        plan_case('float_reject_'+field,bad,action('heartbeat',worker_generation=1),True)
    for val in [0.5,1.5,True,9007199254740992]:
        plan_case('float_reject_action_fence_'+repr(val),acquired,action('heartbeat',worker_generation=val),True)
    for field in ['worker_count','lease_seconds','heartbeat_seconds']:
        bad=copy.deepcopy(state);bad['config'][field]+=0.5;plan_case('float_reject_config_'+field,bad,action(),True)

    request={'numbers':tokens,'cases':cases}
    proc=subprocess.run(['node',str(HERE/'triage_float_runner.cjs'),str(args.adapter)],input=json.dumps(request),text=True,capture_output=True,timeout=90)
    assert proc.returncode==0,proc.stderr[:2000]
    observed=json.loads(proc.stdout);fail=[]
    for token,expect,actual in zip(tokens,numeric_expected,observed['numbers'],strict=True):
        if expect['ok']!=actual['ok'] or expect['ok'] and (expect['content']!=actual['content'] or expect['bits']!=actual['bits']):
            fail.append({'kind':'number','token':token[:180],'expected':expect,'actual':actual})
    for expect,actual in zip(golden,observed['cases'],strict=True):
        if expect['id']!=actual['id'] or not actual['inputsUnchanged'] or (expect['expect']=='accept')!=actual['ok'] or actual['ok'] and expect['value']!=actual['value']:
            fail.append({'kind':'coordinator','id':expect['id'],'expected_status':expect['expect'],'actual_status':actual['ok'],'error':actual.get('error')})
    for item in observed['direct']:
        ok=(item['name']=='negative_zero' and item['ok'] and item['value']=='0\n') or (item['name']!='negative_zero' and not item['ok'])
        if item['name']=='accessor':ok=ok and item['getterCalls']==0
        if not ok:fail.append({'kind':'direct_input','actual':item})
    result={'status':'PASS' if not fail else 'FAIL','adapter_sha256':sha(args.adapter.read_bytes()),
      'oracle_sha256':ORACLE_SHA,'legacy_cases':original_count,'legacy_intentional_expectation_changes':changed,
      'coordinator_cases':len(cases),'numeric_cases':len(tokens),'numeric_classes':classes,
      'accepted_numeric_cases':sum(x['ok'] for x in numeric_expected),'direct_object_cases':len(observed['direct']),
      'all_inputs_unchanged':all(x['inputsUnchanged'] for x in observed['cases']),
      'capabilities':observed['capabilities'],'failures':fail[:30],'failure_count':len(fail),
      'fixture_digest':sha(json.dumps(request,sort_keys=True,separators=(',',':')).encode()),
      'no_network_or_remote_mutations':True,
      'limitations':['Finite differential coverage is not an exhaustive proof over binary64.','Remote CAS transport is not exercised.','Native functions.exec V8 execution is recorded separately.']}
    with args.result.open('x') as f:json.dump(result,f,indent=2);f.write('\n')
    print(json.dumps(result,indent=2))
    return bool(fail)

if __name__=='__main__':raise SystemExit(main())
