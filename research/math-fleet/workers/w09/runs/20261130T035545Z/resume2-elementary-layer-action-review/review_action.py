import datetime
import hashlib
import importlib.util
import json
import re
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
base = (root / 'resume2-elementary-series/ElementaryNormalSeries.lean').read_bytes()
extension = (root / 'resume2-elementary-layer-action/ElementaryLayerAction.inc').read_bytes()
source = (root / 'resume2-elementary-layer-action/ElementaryLayerAction.lean').read_bytes()
assert hashlib.sha256(base).hexdigest() == '323239183d7a315301f24a8db30919d58999d9ac18f44465d1c09351085d1869'
assert hashlib.sha256(extension).hexdigest() == '50c01027d69365c9fdb0f47361987f8bbab7d69f853eb8314a995d7799b0a588'
assert hashlib.sha256(source).hexdigest() == 'db242f0ffeea79b8a316dc244b5b4b8847244d52dcd6f7093e9d3991c57999c2'
assert source == base + b'\n' + extension
assert len(re.findall(r'^theorem\s+', extension.decode(), re.M)) == 14
assert len(re.findall(r'^def\s+', extension.decode(), re.M)) == 9
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
spec = importlib.util.spec_from_file_location('action_review_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source, 'source')
report = {'repository': 'tharunekam/open-math-agents', 'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root', 'source_author': '/root/live_proof_review', 'independent': True,
    'source_sha256': hashlib.sha256(source).hexdigest(), 'extension_sha256': hashlib.sha256(extension).hexdigest(),
    'verdict': 'pass_mathematics_and_source_review_only', 'new_theorem_bodies_read': 14, 'new_definitions_read': 9,
    'exact_frozen_prefix_preserved': True,
    'checks': [
        'Stored ambient normality restricts conjugation to the actual upper subgroup and preserves its actual lower subgroup.',
        'The quotient homomorphism uses the proved preservation inclusion, with its exact representative formula.',
        'Conjugation multiplication has the correct order, and inverse ambient elements provide both inverse laws on the quotient.',
        'Commutativity of the actual quotient makes conjugation by the upper subgroup trivial.',
        'The additive and linear structures use the same canonical commutative and prime-torsion constructions as the rank theorem.',
        'Linearity follows from preservation of repeated addition, not from a supplied linearity hypothesis.',
        'The ambient homomorphism to linear automorphisms has the literal representative conjugation formula and contains K in its kernel.',
        'The canonical finrank reduces to the previously proved stored factor dimension.',
        'Solubility of the actual representation image follows through its actual surjective range restriction.',
        'No induced-module realization, short generator bound, or operator-to-ordinary generator shortcut is supplied or concluded.',
    ], 'corrections_requested': [], 'source_policy': 'pass', 'kernel_checked': False,
    'actual_compilation_or_axiom_reports': False,
    'remaining': ['Pinned compilation of the series and action bundles.', 'Actual intersection-factor and block-power module embeddings.', 'Quantitative induced-module generator theorem.']}
out = root / 'resume2-elementary-layer-action-review/REVIEW.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'sha256': hashlib.sha256(out.read_bytes()).hexdigest(), 'bodies': 14, 'definitions': 9, 'kernel_checked': False}))
