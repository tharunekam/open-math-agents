"""Reproduce the exact Green14 H1 Common, 215 unconditional cut modules and Main."""
from array import array
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

NAMESPACE='OMA.Green15H1Cert'
PACKAGE='Green15H1'
TARGET='OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1'
BASE_HASH='b3e60a2b09b537e2814a3126c3f7bae5969143bff82ba812d213b88c25c4246b'
TRACE_HASH='57ba22b6d775d76e5573af80a37f7a1a8a510e9afa7baac5b1dc6234e82ccb16'
DIRECT_HASH='ee3d3f59cd285c906ba74ff31bfb31ffc6be79f42cc06885944c02dc8a1bf30c'
CAP=3000
NAME='Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1'

def digest(data):
    return sha256(data).hexdigest()

def verified_input(path,expected):
    data=path.read_bytes()
    assert digest(data)==expected,(path,expected)
    return data

def public(source):
    return re.sub(r'^private (def|lemma|theorem|structure|inductive) ',r'\1 ',source,flags=re.M)

def selector(lo,hi,indent,prefix):
    if hi-lo==1:
        return ' '*indent+f'{prefix}B{lo}'
    middle=(lo+hi)//2
    return (' '*indent+f'if k < {middle} then\n'+selector(lo,middle,indent+2,prefix)+'\n'
            +' '*indent+'else\n'+selector(middle,hi,indent+2,prefix))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repaired_ninebit',type=Path)
    parser.add_argument('original_trace',type=Path)
    parser.add_argument('verified_direct_cut82',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--only-cut',type=int,default=None,help='emit Common, one cut and Pilot without the remaining cut files')
    args=parser.parse_args()
    base=verified_input(args.repaired_ninebit,BASE_HASH).decode()
    direct=verified_input(args.verified_direct_cut82,DIRECT_HASH).decode()
    tape=verified_input(args.original_trace,TRACE_HASH)
    trace=array('H');trace.frombytes(tape)
    if sys.byteorder!='little':trace.byteswap()
    assert len(trace)==10875411
    end=array('I',[0])*len(trace)
    height=bytearray(len(trace))
    for i in range(len(trace)-1,-1,-1):
        w=trace[i]
        if w<218:
            left=i+1;right=end[left]
            end[i]=end[right];height[i]=1+max(height[left],height[right])
        elif 256<=w<1846:
            end[i]=i+1;height[i]=1
        else:
            assert 4096<=w<5686
            end[i]=end[i+1];height[i]=1+height[i+1]
    assert end[0]==len(trace)
    rows=[(a,d) for d in range(1,16) for a in range(218-14*d)]
    row_masks=[sum(1<<(a+j*d) for j in range(15)) for a,d in rows]
    pair=[[0]*218 for _ in range(218)]
    for p in range(218):
        for q in range(218):
            if p==q:continue
            for v in (2*p-q,2*q-p,(p+q)//2 if (p+q)%2==0 else -1):
                if 0<=v<218:pair[p][q]|=1<<v
    def choose(may,reds,p):
        assert may>>p&1 and not reds>>p&1
        bits=reds
        while bits:
            low=bits&-bits;bits-=low
            may &= ~pair[p][low.bit_length()-1]
        return may|(1<<p),reds|(1<<p)

    leaf_root={int(n):int(heap) for n,heap in re.findall(r'check_sound 218 cutState(\d+) (\d+) \(by decide \+kernel\)',base)}
    highs={int(n):(int(p),int(l),int(r)) for n,p,l,r in re.findall(r'splitClosed cutState(\d+) (\d+) cutProof(\d+) cutProof(\d+)',base)}
    forced={int(n):(int(a),int(d),int(p),int(child)) for n,a,d,p,child in re.findall(r'forceClosed cutState(\d+) (\d+) (\d+) (\d+) \(by decide \+kernel\) cutProof(\d+)',base)}
    assert len(leaf_root)==215 and len(highs)==214 and len(forced)==2
    def forced_site(i,may):
        rid=trace[i]-4096;left=may&row_masks[rid];assert left.bit_count()==1
        return left.bit_length()-1
    roots={};post=[]
    def top(n,i,may,reds):
        if n in leaf_root:
            roots[n]=(i,may,reds)
        elif n in highs:
            point,l,r=highs[n];assert trace[i]==point
            top(l,i+1,*choose(may,reds,point))
            top(r,end[i+1],may&~(1<<point),reds)
        else:
            a,d,point,child=forced[n]
            assert trace[i]>=4096 and rows[trace[i]-4096]==(a,d) and forced_site(i,may)==point
            top(child,i+1,*choose(may,reds,point))
        post.append(n)
    may=((1<<218)-1)^sum(1<<p for p in (109,110,111));reds=0
    for p in (108,112,217):may,reds=choose(may,reds,p)
    top(0,0,may,reds)
    assert set(roots)==set(leaf_root) and len(post)==431
    assert sum(end[i]-i for i,_,_ in roots.values())+216==len(trace)
    assert roots[82][0]==1750747 and end[1750747]==1756240
    dest=args.output;mod=dest/PACKAGE;mod.mkdir(exist_ok=True,parents=True)
    file_info={}
    def write(name,source):
        data=source.encode();(mod/(name+'.lean')).write_bytes(data)
        file_info[name]={'sha256':digest(data),'bytes':len(data)}
    point0=base.index('private def preferAction')
    guard=base[:point0].replace('namespace OMA.W315Gap112','namespace '+NAMESPACE)
    guard=public(guard)
    joins=public(base[base.index('private lemma splitClosed'):base.index('set_option maxHeartbeats 0 in\nset_option maxRecDepth 30000 in\nprivate theorem cutProof')])
    direct_generic=public(direct[direct.index('private def directAction'):direct.index('private def directBlock0')])
    endpoint=base[base.index('private def Forces'):base.index('end OMA.W315Gap112')]
    endpoint=public(endpoint).replace('theorem endpointCase :','theorem endpointCase (closed : Closed initial) :')
    assert endpoint.count('(finiteObstruction ext)')==1
    endpoint=endpoint.replace('(finiteObstruction ext)','(closed ext)')
    replay='''def replayAt (words : Nat → Nat) (fuel : Nat) (s : State) : Bool :=
  directCheckWith (fun t i => directAction t (words i)) (fun i => words i / 1024) fuel s 0

theorem replayAt_sound (words : Nat → Nat) (fuel : Nat) (s : State)
    (ok : replayAt words fuel s = true) : Closed s :=
  directCheckWith_sound (fun t i => directAction t (words i)) (fun i => words i / 1024)
    (fun t i c hc hb => directAction_sound t (words i) c hc hb) fuel s 0 ok

'''
    common=guard+direct_generic+replay+joins+endpoint+'end '+NAMESPACE+'\n'
    assert common.count('def cutState')==431 and 'finiteObstruction' not in common
    write('Common',common)
    maximums={};cuts={}
    def emit_cut(n):
        root,may,reds=roots[n]
        state_defs=[f'private def state0 : State := cutState{n}\n\n']
        proofs=[];chunks=[];state_count=1
        def child(parent,op,v):
            nonlocal state_count
            node=state_count;state_count+=1
            state_defs.append(f'private def state{node} : State := {op} state{parent} {v}\n\n')
            return node
        def part(node,start,may,reds):
            size=end[start]-start
            if size<=CAP:
                words=[]
                for i in range(start,end[start]):
                    w=trace[i]
                    if w<218:out=1+4*w+1024*(end[i+1]-start)
                    else:
                        row=w-4096 if w>=4096 else w-256;a,d=rows[row];out=2+4*(16*a+d)
                    assert 0<out<1<<24
                    words.append(out)
                packed=b''.join(w.to_bytes(3,'little') for w in words)
                chunks.append({'state':node,'first':start,'end':end[start],'fuel':height[start],'sha256':digest(packed)})
                tag=f'pack{node}';blocks=[int.from_bytes(packed[j:j+384],'little') for j in range(0,len(packed),384)]
                proofs.extend(f'private def {tag}B{j} : Nat := {hex(w)}\n\n' for j,w in enumerate(blocks))
                proofs.append(f'private def {tag}Block (k : Nat) : Nat :=\n'+selector(0,len(blocks),2,tag)+'\n\n')
                proofs.append(f'private def {tag}Word (i : Nat) : Nat :=\n  if i < {size} then ({tag}Block (i/128) >>> (24*(i%128))) % 16777216 else 0\n\n')
                proofs.append(f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 30000 in\nprivate def proof{node} : Closed state{node} :=\n  replayAt_sound {tag}Word {height[start]} state{node} (by decide +kernel)\n\n')
                return
            w=trace[start]
            if w<218:
                l=child(node,'choose',w);part(l,start+1,*choose(may,reds,w))
                r=child(node,'erase',w);part(r,end[start+1],may&~(1<<w),reds)
                body=f'splitClosed state{node} {w} proof{l} proof{r}'
            else:
                assert w>=4096
                a,d=rows[w-4096];v=forced_site(start,may)
                c=child(node,'choose',v);part(c,start+1,*choose(may,reds,v))
                body=f'forceClosed state{node} {a} {d} {v} (by decide +kernel) proof{c}'
            proofs.append(f'private def proof{node} : Closed state{node} :=\n  {body}\n\n')
        part(0,root,may,reds)
        module=f'Cut{n:03d}';ns=f'{NAMESPACE}.{module}'
        content=f'import {PACKAGE}.Common\n\nnamespace {ns}\n\n'+''.join(state_defs)+''.join(proofs)
        content+=f'theorem verified : Closed cutState{n} := proof0\n\nend {ns}\n'
        write(module,content)
        sizes=[x['end']-x['first'] for x in chunks]
        assert sum(sizes)+state_count-len(chunks)==end[root]-root
        cuts[str(n)]={'native_first':root,'native_end':end[root],'outer_heap':leaf_root[n],'local_states':state_count,'chunks':chunks}
        maximums[n]=max(sizes)
    all_ids=sorted(roots)
    ids=all_ids if args.only_cut is None else [args.only_cut]
    for n in ids:emit_cut(n)
    def outer(pilot=None):
        dep=all_ids if pilot is None else [pilot]
        code=f'import {PACKAGE}.Common\n'+''.join(f'import {PACKAGE}.Cut{n:03d}\n' for n in dep)
        ns=NAMESPACE+('.Assembly' if pilot is None else '.Pilot')
        code+='\nnamespace '+ns+'\n\n'
        if pilot is not None:
            code+='structure RemainingCuts : Prop where\n'+''.join(f'  cut{n} : Closed cutState{n}\n' for n in all_ids if n!=pilot)+'\n'
        for n in post:
            arg='' if pilot is None else ' (evidence : RemainingCuts)'
            def call(k):
                return f'top{k}' if pilot is None else f'(top{k} evidence)'
            if n in leaf_root:
                body=f'{NAMESPACE}.Cut{n:03d}.verified' if pilot is None or n==pilot else f'evidence.cut{n}'
            elif n in highs:
                v,l,r=highs[n];body=f'splitClosed cutState{n} {v} {call(l)} {call(r)}'
            else:
                a,d,v,c=forced[n];body=f'forceClosed cutState{n} {a} {d} {v} (by decide +kernel) {call(c)}'
            code+=f'private def top{n}{arg} : Closed cutState{n} :=\n  {body}\n\n'
        if pilot is None:
            code+=f'theorem result : {TARGET} := endpointCase top0\n\nend {ns}\n\n'
            code+=f'theorem OMA.solution : {TARGET} := {ns}.result\n\n#print axioms OMA.solution\n'
        else:
            code+=f'theorem result (evidence : RemainingCuts) : {TARGET} := endpointCase (top0 evidence)\n\nend {ns}\n\n'
            code+=f'#print axioms {NAMESPACE}.Cut{pilot:03d}.verified\n#print axioms {ns}.result\n'
        return code
    if args.only_cut is None:
        write('Main',outer())
        batches=[[] for _ in range(16)];work=[0]*16
        for n in sorted(all_ids,key=lambda k:-(end[roots[k][0]]-roots[k][0])):
            j=min(range(16),key=work.__getitem__);batches[j].append(n);work[j]+=end[roots[n][0]]-roots[n][0]
    else:batches=[[args.only_cut]];work=[end[roots[args.only_cut][0]]-roots[args.only_cut][0]]
    pilot=82 if args.only_cut is None else args.only_cut
    write('Pilot',outer(pilot))
    manifest={'target':TARGET,'namespace':NAMESPACE,'repaired_source_sha256':BASE_HASH,
      'original_trace_sha256':TRACE_HASH,'verified_direct_source_sha256':DIRECT_HASH,
      'records':len(trace),'cap':CAP,'pilot_cut':pilot,'all_cut_ids':all_ids,'files':file_info,'cuts':cuts,
      'batches':batches,'batch_record_weights':work,'only_cut':args.only_cut}
    (dest/'manifest.json').write_text(json.dumps(manifest,sort_keys=True,indent=2)+'\n')
    print(json.dumps({'file_count':len(file_info),'source_bytes':sum(x['bytes'] for x in file_info.values()),
         'local_checks':sum(len(x['chunks']) for x in cuts.values()),'largest_local_check':max(maximums.values()),
         'Common':file_info['Common'],'Pilot':file_info['Pilot'],'Main':file_info.get('Main'),
         'Cut082':file_info.get('Cut082'),'manifest_sha256':digest((dest/'manifest.json').read_bytes())}))

if __name__=='__main__':main()
