import hashlib
import importlib.util
import json
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
packet = root / 'resume2-structural-transfer'
inputs = [
    ('resume2-support-relabelling/SupportRelabelling.lean', '5935e1e81df3a5a344bb5bbd8170cbd9080a6319dabba63405bacb59bd2558c9'),
    ('resume2-global-count-transfer/ElementaryContainerOverhead.lean', '220972c5d8d61e55624fbe4a3df87559c294fd591bed14ecc3de389edd4f5ab9'),
    ('resume2-global-count-transfer/GlobalSolubleCountTransfer.inc', 'd0bf669eaeccfe7eb8460cda9868215540e7f8fff5732ba59894d942b8d0b611'),
]
bodies, records = [], []
for path, expected in inputs:
    data = (root / path).read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected, path
    body = data.decode().removeprefix('import Mathlib\n').strip()
    bodies.append(body)
    records.append({'path': path, 'sha256': expected, 'bytes': len(data), 'normalized_body_sha256': hashlib.sha256(body.encode()).hexdigest()})
extension = (packet / 'StructuralTransfer.inc').read_bytes()
source = ('import Mathlib\n\n' + '\n\n'.join(bodies + [extension.decode().strip()]) + '\n').encode()
assert len(source) < 262144
for body in bodies:
    assert source.decode().count(body) == 1
out = packet / 'StructuralTransfer.lean'
out.write_bytes(source)
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
assert hashlib.sha256(adapter_path.read_bytes()).hexdigest() == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
spec = importlib.util.spec_from_file_location('structural_transfer_policy', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source, 'source')
report = {'repository': 'tharunekam/open-math-agents', 'inputs': records,
    'assembly': 'One import Mathlib, normalized complete support-relabelling body, elementary-overhead body, exact global-transfer extension and new structural extension separated by two LF; final LF.',
    'source': {'path': str(out.relative_to(root)), 'bytes': len(source), 'sha256': hashlib.sha256(source).hexdigest(), 'git_blob': adapter.blob_id(source)},
    'extension': {'path': 'resume2-structural-transfer/StructuralTransfer.inc', 'bytes': len(extension), 'sha256': hashlib.sha256(extension).hexdigest()},
    'new_public_theorems': 5, 'new_explicit_hypothesis_definitions': 1,
    'source_policy': 'pass_unchanged_adapter', 'independent_review': 'pending',
    'compiler_executed': False, 'kernel_checked': False, 'actual_axiom_reports_observed': False,
    'remaining_mathematical_inputs': ['Soluble permutation-order bound.', 'Existence of a fixed C satisfying the literal ordinary tuple bound FinLargeOrbitTupleBound C.'],
    'target_H2_claim': 'Conditional implication only.'}
(packet / 'INPUTS.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'source': report['source'], 'extension': report['extension']}))
