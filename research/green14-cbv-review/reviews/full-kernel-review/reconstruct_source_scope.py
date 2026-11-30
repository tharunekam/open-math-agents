from pathlib import Path
import hashlib, json, re
import argparse
parser=argparse.ArgumentParser(description='Reconstruct the exact Common/Pilot/Main source hashes from the pinned repaired abstract source. No Lean run.')
parser.add_argument('repaired_abstract', type=Path)
args=parser.parse_args()
base=args.repaired_abstract.read_text()
direct=json.loads("\"private def directAction (s : State) (w : Nat) : Action :=\\n  if w%4=1 then rawAction s none ((w/4)%256) true\\n  else if w%4=2 then rawAction s (some ((w/4)/16,(w/4)%16)) 0 false\\n  else .unknown\\n\\nprivate theorem directAction_sound (s : State) (w : Nat) (c : Nat → Bool)\\n    (hc : Compatible s c) (hb : NoBlueRuns c) : (directAction s w).Sound c := by\\n  unfold directAction\\n  split\\n  · exact raw_sound s none _ true c hc hb\\n  · split\\n    · exact raw_sound s (some _) 0 false c hc hb\\n    · trivial\\n\\nprivate def directCheckWith (step : State → Nat → Action) (right : Nat → Nat) :\\n    Nat → State → Nat → Bool\\n  | 0, _, _ => false\\n  | n+1, s, i =>\\n    match step s i with\\n    | .unknown => false\\n    | .conflict _ _ => true\\n    | .forced _ _ p => directCheckWith step right n (choose s p) (i+1)\\n    | .splitAt p => directCheckWith step right n (choose s p) (i+1) &&\\n        directCheckWith step right n (erase s p) (right i)\\n\\nprivate theorem directCheckWith_sound (step : State → Nat → Action) (right : Nat → Nat)\\n    (sound : ∀ (s : State) (i : Nat) (c : Nat → Bool),\\n      Compatible s c → NoBlueRuns c → (step s i).Sound c)\\n    (n : Nat) (s : State) (i : Nat) (ok : directCheckWith step right n s i = true) : Closed s := by\\n  intro c hr hb hc\\n  induction n generalizing s i with\\n  | zero =>\\n    change false = true at ok\\n    cases ok\\n  | succ n ih =>\\n    have good := sound s i c hc hb\\n    cases h : step s i with\\n    | unknown => simp only [directCheckWith, h, Bool.false_eq_true] at ok\\n    | conflict a d => simpa only [h, Action.Sound] using good\\n    | forced a d p =>\\n      have hp : HasRed c p := by simpa only [h, Action.Sound] using good\\n      exact ih (choose s p) (i+1) (by simpa only [directCheckWith, h] using ok)\\n        (choose_compatible hc hr hp)\\n    | splitAt p =>\\n      simp only [directCheckWith, h, Bool.and_eq_true] at ok\\n      by_cases hp : HasRed c p\\n      · exact ih (choose s p) (i+1) ok.1 (choose_compatible hc hr hp)\\n      · exact ih (erase s p) (right i) ok.2 (erase_compatible hc hp)\\n\\n\"")
assert hashlib.sha256(base.encode()).hexdigest()=='b3e60a2b09b537e2814a3126c3f7bae5969143bff82ba812d213b88c25c4246b'
ns='OMA.Green15H1Cert'
target='OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1'
def public(x): return re.sub(r'^private (def|lemma|theorem|structure|inductive) ',r'\1 ',x,flags=re.M)
guard=public(base[:base.index('private def preferAction')].replace('namespace OMA.W315Gap112','namespace '+ns))
joins=public(base[base.index('private lemma splitClosed'):base.index('set_option maxHeartbeats 0 in\nset_option maxRecDepth 30000 in\nprivate theorem cutProof')])
endpoint=public(base[base.index('private def Forces'):base.index('end OMA.W315Gap112')])
assert endpoint.count('(finiteObstruction ext)')==1
endpoint=endpoint.replace('theorem endpointCase :','theorem endpointCase (closed : Closed initial) :').replace('(finiteObstruction ext)','(closed ext)')
replay="""def replayAt (words : Nat → Nat) (fuel : Nat) (s : State) : Bool :=
  directCheckWith (fun t i => directAction t (words i)) (fun i => words i / 1024) fuel s 0

theorem replayAt_sound (words : Nat → Nat) (fuel : Nat) (s : State)
    (ok : replayAt words fuel s = true) : Closed s :=
  directCheckWith_sound (fun t i => directAction t (words i)) (fun i => words i / 1024)
    (fun t i c hc hb => directAction_sound t (words i) c hc hb) fuel s 0 ok

"""
common=guard+public(direct)+replay+joins+endpoint+'end '+ns+'\n'
leaves={int(n):int(heap) for n,heap in re.findall(r'check_sound 218 cutState(\d+) (\d+) \(by decide \+kernel\)',base)}
splits={int(n):tuple(map(int,(v,l,r))) for n,v,l,r in re.findall(r'splitClosed cutState(\d+) (\d+) cutProof(\d+) cutProof(\d+)',base)}
forces={int(n):tuple(map(int,(a,d,v,c))) for n,a,d,v,c in re.findall(r'forceClosed cutState(\d+) (\d+) (\d+) (\d+) \(by decide \+kernel\) cutProof(\d+)',base)}
seen=set(); post=[]
def walk(n):
    assert n not in seen
    seen.add(n)
    if n in splits:
        _,l,r=splits[n]; walk(l);walk(r)
    elif n in forces: walk(forces[n][-1])
    else: assert n in leaves
    post.append(n)
walk(0)
assert seen==set(range(431))
assert len(leaves)==215 and len(splits)==214 and len(forces)==2
ids=sorted(leaves)
def outer(pilot=None):
    dep=ids if pilot is None else [pilot]
    txt='import Green15H1.Common\n'+''.join(f'import Green15H1.Cut{n:03d}\n' for n in dep)
    asm=ns+('.Assembly' if pilot is None else '.Pilot')
    txt+='\nnamespace '+asm+'\n\n'
    if pilot is not None:
        txt+='structure RemainingCuts : Prop where\n'+''.join(f'  cut{n} : Closed cutState{n}\n' for n in ids if n!=pilot)+'\n'
    for n in post:
        arg='' if pilot is None else ' (evidence : RemainingCuts)'
        def call(k):return f'top{k}' if pilot is None else f'(top{k} evidence)'
        if n in leaves: body=f'{ns}.Cut{n:03d}.verified' if pilot is None or n==pilot else f'evidence.cut{n}'
        elif n in splits:
            v,l,r=splits[n];body=f'splitClosed cutState{n} {v} {call(l)} {call(r)}'
        else:
            a,d,v,c=forces[n];body=f'forceClosed cutState{n} {a} {d} {v} (by decide +kernel) {call(c)}'
        txt+=f'private def top{n}{arg} : Closed cutState{n} :=\n  {body}\n\n'
    if pilot is None:
        txt+=f'theorem result : {target} := endpointCase top0\n\nend {asm}\n\n'
        txt+=f'theorem OMA.solution : {target} := {asm}.result\n\n#print axioms OMA.solution\n'
    else:
        txt+=f'theorem result (evidence : RemainingCuts) : {target} := endpointCase (top0 evidence)\n\nend {asm}\n\n'
        txt+=f'#print axioms {ns}.Cut{pilot:03d}.verified\n#print axioms {asm}.result\n'
    return txt
pilot,main=outer(82),outer()
expected={'Common':'d08033552cfb28043ac8ad819e91b9d53e4701ad6b1504ad6c0d79d5fc8b3ae4','Pilot':'1b92c64a90fbc38888313ce236536ee525e7821c2bf957df524fb98b190db8ff','Main':'95ac2f58f70a52fc53d75413489bc6a47bf3464b6b3cb2c03467b2d251af1b61'}
report={'method':'Independently reconstructed Common plus outer Pilot/Main source from pinned repaired source, direct checker fragment and DFS of original cut dependency graph; no native trace replay and no Lean run.',
'total_cut_ids':len(ids),'split_nodes':len(splits),'force_nodes':len(forces),'all_outer_states':len(seen),'pilot_unconditional_cuts':[82],'pilot_assumed_cuts':[n for n in ids if n!=82],'main_direct_cut_references':len(re.findall(r'OMA\.Green15H1Cert\.Cut\d+\.verified',main)),'main_evidence_mentions':main.count('evidence'),'common_has_finite_obstruction':('finiteObstruction' in common),'sources':{}}
for name,src in [('Common',common),('Pilot',pilot),('Main',main)]:
    digest=hashlib.sha256(src.encode()).hexdigest()
    report['sources'][name]={'bytes':len(src.encode()),'sha256':digest,'matches_actual_pilot_log':digest==expected[name]}
    assert digest==expected[name], (name,digest)
print(json.dumps(report,indent=2))

