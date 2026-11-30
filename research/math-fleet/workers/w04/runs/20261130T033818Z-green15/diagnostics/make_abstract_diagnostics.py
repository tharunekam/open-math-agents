from pathlib import Path
from array import array
import re,sys
p=Path(sys.argv[1]); d=Path(sys.argv[2]); d.mkdir(parents=True,exist_ok=True)
orig=p.read_text()
rx=re.compile(r'set_option maxHeartbeats 0 in\nset_option maxRecDepth 30000 in\nprivate theorem cutProof(\d+) : Closed cutState\1 :=\n  check_sound 218 cutState\1 (\d+) \(by decide \+kernel\)')
leaves={int(m[1]):int(m[2]) for m in rx.finditer(orig)};assert len(leaves)==215
src=rx.sub(lambda m:f'private theorem cutProof{m[1]} : Closed cutState{m[1]} :=\n  evidence.cut{m[1]}',orig)
first=src.index('private theorem cutProof');last=src.index('private theorem finiteObstruction')
structure='''/-- Diagnostic input: independently completed subtree proofs. -/
structure CutEvidence : Prop where
'''+''.join(f'  cut{i} : Closed cutState{i}\n' for i in leaves)+'\n'
lines=src[first:last].splitlines(keepends=True)
for i,line in enumerate(lines):
 if line.startswith('private theorem cutProof'): lines[i]=line.replace(' : Closed',' (evidence : CutEvidence) : Closed')
 elif not line.startswith('  evidence.'): lines[i]=re.sub(r'\b(cutProof\d+)\b',r'(\1 evidence)',line)
src=src[:first]+structure+''.join(lines)+src[last:]
src=src.replace('private theorem finiteObstruction : Closed initial := cutProof0','private theorem finiteObstruction (evidence : CutEvidence) : Closed initial := cutProof0 evidence').replace('theorem endpointCase : OMA.R_', 'theorem endpointCase (evidence : CutEvidence) : OMA.R_').replace('e217 gap (finiteObstruction ext)','e217 gap (finiteObstruction evidence ext)')
src=src[:src.index('theorem OMA.solution')]+'''/-- Conditional validation of the complete endpoint transfer and all subtree joins. -/
theorem OMA.green15_diagnostic (evidence : OMA.W315Gap112.CutEvidence) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.W315Gap112.endpointCase evidence

#print axioms OMA.green15_diagnostic
'''
(d/'Green15ControlDiagnostic.lean').write_text(src)

probe='\nnamespace OMA.W315Gap112\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 30000 in\nprivate theorem timedSubtree82 : Closed cutState82 :=\n  check_sound 218 cutState82 3309 (by decide +kernel)\n#print axioms timedSubtree82\nend OMA.W315Gap112\n'
(d/'Green15TimedSubtree.lean').write_text(src+probe)
