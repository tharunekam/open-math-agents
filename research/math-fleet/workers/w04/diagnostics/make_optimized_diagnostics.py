"""Generate the strict conditional control and real cut-82 probe for the optimized H1 proof."""
from pathlib import Path
from hashlib import sha256
import argparse
import re

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('optimized_proof',type=Path)
parser.add_argument('out_directory',type=Path)
args=parser.parse_args()
source=args.optimized_proof.read_bytes()
assert sha256(source).hexdigest()=='0583f8a128976e31e04cd0ec87d10dd3a0501f055168cb190b0ed7afc75afee2'
source=source.decode()
first=source.index('set_option maxHeartbeats 0 in\nset_option maxRecDepth 30000 in\nprivate def cutProof')
last=source.index('private def finiteObstruction')
prefix,joins,tail=source[:first],source[first:last],source[last:]
leaf_re=re.compile(r'set_option maxHeartbeats 0 in\nset_option maxRecDepth 30000 in\nprivate def cutProof(\d+) : Closed cutState\1 :=\n  check_sound 218 cutState\1 (\d+) \(by decide \+kernel\)')
leaves={int(m[1]):int(m[2]) for m in leaf_re.finditer(joins)}
assert len(leaves)==215 and leaves[82]==3309
joins,changed=leaf_re.subn(lambda m: f'private def cutProof{m[1]} : Closed cutState{m[1]} :=\n  evidence.cut{m[1]}',joins)
assert changed==215
structure='''/-- Diagnostic input: independently completed subtree proofs. -/
structure CutEvidence : Prop where
'''+''.join(f'  cut{n} : Closed cutState{n}\n' for n in leaves)+'\n'
lines=joins.splitlines(keepends=True)
join_count=0
for i,line in enumerate(lines):
    if line.startswith('private def cutProof'):
        lines[i]=line.replace(' : Closed',' (evidence : CutEvidence) : Closed')
        join_count+=1
    elif not line.startswith('  evidence.'):
        lines[i]=re.sub(r'\b(cutProof\d+)\b',r'(\1 evidence)',line)
assert join_count==431
def replace_once(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)
tail=replace_once(tail,
    'private def finiteObstruction : Closed initial := cutProof0',
    'private def finiteObstruction (evidence : CutEvidence) : Closed initial := cutProof0 evidence')
tail=replace_once(tail,'def endpointCase : OMA.R_','def endpointCase (evidence : CutEvidence) : OMA.R_')
tail=replace_once(tail,'e217 gap (finiteObstruction ext)','e217 gap (finiteObstruction evidence ext)')
tail=tail[:tail.index('theorem OMA.solution')]+'''/-- Conditional validation of the complete endpoint transfer and all subtree joins. -/
theorem OMA.green15_diagnostic (evidence : OMA.W315Gap112.CutEvidence) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.W315Gap112.endpointCase evidence

#print axioms OMA.green15_diagnostic
'''
control=prefix+structure+''.join(lines)+tail
assert 'check_sound 218 cutState' not in control
assert control.count('evidence.cut')==215
probe='''
namespace OMA.W315Gap112
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def timedSubtree82 : Closed cutState82 :=
  check_sound 218 cutState82 3309 (by decide +kernel)
#print axioms timedSubtree82
end OMA.W315Gap112
'''
args.out_directory.mkdir(parents=True,exist_ok=True)
for filename,data in [('Green15ControlDiagnostic.lean',control),('Green15TimedSubtree.lean',control+probe)]:
    encoded=data.encode()
    (args.out_directory/filename).write_bytes(encoded)
    print(filename,len(encoded),sha256(encoded).hexdigest())
