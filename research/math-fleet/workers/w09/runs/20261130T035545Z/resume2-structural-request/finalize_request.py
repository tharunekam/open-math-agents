"""Bind actual committed guards; leave the preparation snapshot unchanged."""
from pathlib import Path
import datetime
import hashlib
import importlib.util
import json

ROOT = Path('/workspace/scratch/3918fc265f7d')
HERE = ROOT/'resume2-structural-request'
GUARD_COMMIT = 'a0f0fb8a213b31c857cc00d2d20225f8f2b24dde'
PREFIX = 'research/math-fleet/workers/w09/runs/20261130T035545Z/'
adapter_path=ROOT/'resume2-helper-request/adapter/verify.py'
assert hashlib.sha256(adapter_path.read_bytes()).hexdigest() == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
spec=importlib.util.spec_from_file_location('unchanged_adapter',adapter_path)
adapter=importlib.util.module_from_spec(spec);spec.loader.exec_module(adapter)

data=json.loads((HERE/'request.template.json').read_text())
for h in data['helpers']:
    assert h['guard']['commit'] is None
    h['guard']['commit']=GUARD_COMMIT
raw=(json.dumps(data,indent=2)+'\n').encode()
checked=adapter.validate_request(raw)
key=adapter.verification_key(checked)
helper_checks=[];total_bytes=0;names=[]
for h in checked['helpers']:
    inputs={}
    for role in ['source','guard']:
        ref=h[role];assert ref['path'].startswith(PREFIX)
        p=ROOT/ref['path'][len(PREFIX):]
        b=p.read_bytes();inputs[role]=b
        assert adapter.digest(b)==ref['sha256']
        assert adapter.blob_id(b)==ref['git_blob']
        assert len(b) <= (adapter.MAX_SOURCE_BYTES if role=='source' else adapter.MAX_GUARD_BYTES)
        total_bytes+=len(b)
    assembled,audit=adapter.assembled_bytes(h,inputs['source'],inputs['guard'])
    helper_checks.append({'id':h['id'],'source':h['source'],'guard':h['guard'],
        'pairs':len(h['declarations']),'expected_actual_reports':2*len(h['declarations']),
        'source_bytes':len(inputs['source']),'guard_bytes':len(inputs['guard']),
        'assembled_bytes':len(assembled),'assembled_sha256':adapter.digest(assembled),
        'audit_suffix_sha256':adapter.digest(audit)})
    names.extend(d[k] for d in h['declarations'] for k in ['name','guard_name'])
assert total_bytes<=adapter.MAX_BATCH_BYTES
assert len(names)==len(set(names))==116
prior=(ROOT/'resume2-container-request/request.json').read_bytes()
assert adapter.digest(prior)=='4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999'
prior_names={d['name'] for h in json.loads(prior)['helpers'] for d in h['declarations']}
assert not prior_names.intersection(names)
(HERE/'request.json').write_bytes(raw)
result={
 'schema_version':1,'repository':'tharunekam/open-math-agents',
 'prepared_by':'/root','prepared_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'full_request_schema_and_exact_local_assembly_pass_pending_independent_final_binding_review',
 'request_sha256':adapter.digest(raw),'request_bytes':len(raw),'verification_key':key,
 'guard_commit':GUARD_COMMIT,'guard_exact_immutable_readback_performed_by_root':True,
 'guard_readback_record':'GUARD_IMMUTABLE_READBACK.json',
 'source_exact_immutable_readback_record':'IMMUTABLE_SOURCE_READBACK.json',
 'guard_review':'resume2-structural-request-review/GUARD_REVIEW.json',
 'guard_review_sha256':'d11dbd129abb2c5006cb2971885be3c558acbb82970da55d1f0a557f5ae0c3be',
 'guard_review_commit':GUARD_COMMIT,
 'unchanged_adapter_sha256':adapter.digest(adapter_path.read_bytes()),
 'helpers':helper_checks,'helper_count':len(helper_checks),'pairs':58,
 'expected_actual_reports':116,'total_source_guard_bytes':total_bytes,
 'limits':{'helpers':4,'pairs_per_helper':32,'pairs_per_batch':64,'request_bytes':32768,
           'source_bytes':adapter.MAX_SOURCE_BYTES,'guard_bytes':adapter.MAX_GUARD_BYTES,
           'batch_bytes':adapter.MAX_BATCH_BYTES},
 'current_56_pair_request_unchanged':True,'selected_source_name_overlap_with_current_request':[],
 'actual_compiler_executed':False,'kernel_checked':False,'actual_axiom_reports_observed':False,
 'workflow_runtime_adapter_and_policy_unchanged':True,
 'execution_requires':'The existing adapter still performs actual Git-tree, event, runtime, compiler and actual-axiom validation. This preparation does not stand in for those gates.',
 'independent_final_binding_review':'pending',
}
(HERE/'FINAL_PREFLIGHT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['request_sha256','request_bytes','verification_key','helper_count','pairs','expected_actual_reports','total_source_guard_bytes']}))
