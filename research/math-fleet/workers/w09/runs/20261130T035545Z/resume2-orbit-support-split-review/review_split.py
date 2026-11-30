import datetime
import hashlib
import importlib.util
import json
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
packet = root / 'resume2-orbit-support-split'
source = (packet / 'OrbitSupportSplit.lean').read_bytes()
extension = (packet / 'OrbitSupportSplit.inc').read_bytes()
assert hashlib.sha256(source).hexdigest() == 'fa8478a47e3fdafb8120adcb457bb9dce97fed7bb5d48a9ecd2be98142cfe185'
assert hashlib.sha256(extension).hexdigest() == '730b3f2ac6daae554bf1ff7bf9dfe34fcea412225cfa296c11ba59c1f8fb98e7'
inputs = json.loads((packet / 'INPUTS.json').read_text())
bodies = []
for item in inputs['inputs']:
    data = (root / item['path']).read_bytes()
    assert hashlib.sha256(data).hexdigest() == item['sha256']
    text = data.decode()
    assert text.startswith('import Mathlib\n')
    body = text.removeprefix('import Mathlib\n').strip()
    assert hashlib.sha256(body.encode()).hexdigest() == item['normalized_body_sha256']
    assert source.decode().count(body) == 1
    bodies.append(body)
expected = ('import Mathlib\n\n' + '\n\n'.join(bodies + [extension.decode().strip()]) + '\n').encode()
assert source == expected
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
assert hashlib.sha256(adapter_path.read_bytes()).hexdigest() == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
spec = importlib.util.spec_from_file_location('split_review_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source, 'source')
report = {
    'schema_version': 1, 'repository': 'tharunekam/open-math-agents',
    'reviewer': '/root', 'source_author': '/root/repository_scope_audit', 'independent': True,
    'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'verdict': 'pass_ordinary_mathematical_and_source_review_only',
    'source': {'path': 'resume2-orbit-support-split/OrbitSupportSplit.lean', 'sha256': hashlib.sha256(source).hexdigest(), 'bytes': len(source)},
    'extension': {'sha256': hashlib.sha256(extension).hexdigest(), 'bytes': len(extension), 'public_theorems_reviewed': 34},
    'exact_dependency_body_assembly': True,
    'all_new_theorem_bodies_and_definitions_read': True,
    'mathematical_checks': [
        'Invariance under a group also gives invariance of the complement by inverse action; the two subtype supports are a genuine disjoint sum.',
        'Restriction is an actual permutation homomorphism, with the inverse restricted using the same invariance proof.',
        'Actual subgroup orbit membership on a support is equivalent to ambient orbit membership; surjectivity does not enlarge subgroup orbits.',
        'The simultaneous restriction into the two actual image groups is faithful, and its map on subgroups is injective.',
        'The second projection as ambient permutations equals the original subgroup restriction, by explicit nested map witnesses.',
        'Fiber cardinalities are constant on actual orbits, and the library orbit subtype is explicitly equivalent to the selected partition fiber.',
        'The small and large support degrees sum to n, including empty supports and n=0, without an implicit nonempty-domain assumption.',
        'Solubility is transferred through the actual restriction images; small-image orbits are all below C.',
        'Only admissible subgroups with the designated actual orbit relation are encoded and counted; their second images retain the lower orbit-size bound C.',
        'The ambient contained-subgroup type is equivalent to actual subgroups of the container with that same-orbit condition.',
        'The kernel-lift estimate uses precisely these admissible images, with identity padding to a common tuple length k.',
        'The real exponent step uses the exact degree sum and 32*k<=largeDegree, without requiring g to be nonnegative.',
    ],
    'explicit_remaining_hypotheses': [
        'A short ordinary generating tuple for every actual large-orbit subgroup image.',
        'The small-image subgroup bound, to be obtained by relabelling the exact H2 local premise.',
        'The product of small/large image orders is at most 2^(2*n).',
    ],
    'corrections_requested': [], 'unchanged_adapter_source_policy': 'pass',
    'compiler_executed': False, 'kernel_checked': False, 'actual_axiom_reports_observed': False,
}
out = root / 'resume2-orbit-support-split-review/REVIEW.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'review': str(out.relative_to(root)), 'sha256': hashlib.sha256(out.read_bytes()).hexdigest(), 'bytes': out.stat().st_size}))
