import datetime
import hashlib
import importlib.util
import json
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
base_path = root / 'resume2-large-orbit-research/AbelianLayerAugmentation.lean'
extension_path = root / 'resume2-large-orbit-series/NormalSeriesTupleCertificate.inc'
source_path = root / 'resume2-large-orbit-series/NormalSeriesTupleCertificate.lean'
base, extension, source = (p.read_bytes() for p in (base_path, extension_path, source_path))
assert hashlib.sha256(base).hexdigest() == 'd217a2cf2ece1f4f36cb9a40c48a3e540c09d4fc75748ec0d75b9eabe00b9a07'
assert hashlib.sha256(extension).hexdigest() == '816504d22829b6b2990bffb70beacec01af23d36d700ac0a0be8b9325c2cf28e'
assert hashlib.sha256(source).hexdigest() == 'a27b570c4ae822691772e3733d61291d74f0fe256ac285315c4112e34571c240'
assert source == base + extension
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
assert hashlib.sha256(adapter_path.read_bytes()).hexdigest() == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
spec = importlib.util.spec_from_file_location('series_review_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source, 'source')
manifest = json.loads((root / 'resume2-large-orbit-series/MANIFEST.json').read_text())
assert manifest['new_public_theorems'] == 18
assert len(manifest['declarations']) == 20
report = {
    'schema_version': 1,
    'repository': 'tharunekam/open-math-agents',
    'reviewer': '/root',
    'source_author': '/root/live_proof_review',
    'independent': True,
    'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'verdict': 'pass_ordinary_mathematical_and_source_review_only',
    'source': {'path': str(source_path.relative_to(root)), 'sha256': hashlib.sha256(source).hexdigest(), 'bytes': len(source)},
    'extension': {'path': str(extension_path.relative_to(root)), 'sha256': hashlib.sha256(extension).hexdigest(), 'bytes': len(extension)},
    'all_18_new_public_theorem_bodies_read': True,
    'definitions_reviewed': ['append', 'AbelianLayer', 'Certificate', 'Certificate.concat'],
    'theorems': manifest['declarations'][2:],
    'mathematical_checks': [
        'For normal K, the actual set H*K is a subgroup: multiplication uses h2^-1*k1*h2 and inverse uses h*k^-1*h^-1, with correct noncommutative order.',
        'Join membership factors through this actual product subgroup; top join therefore supplies the reviewed one-layer hypothesis.',
        'Fin tuple concatenation has exact length a+b and its closure is exactly the join of the separate closures; the zero tuple has bottom closure.',
        'Every layer explicitly stores normal endpoints, inclusion, actual tuple, commutator membership and ambient-conjugate generation modulo the lower endpoint.',
        'Certificate.refl requires normality, so empty-series endpoints do not silently gain normality.',
        'Concatenation preserves the endpoints and exact b+a cost; the induction on the upper certificate only reassociates natural addition.',
        'Descending augmentation changes H after each actual tuple and maintains its supplement property, yielding ordinary generation only after reaching bottom.',
        'Kernel/image assembly first lifts actual image elements, obtains H*ker=G, then appends the kernel certificate tuple with exact m+c length.',
        'No short ordinary generating tuple is asserted for arbitrary proper normal subgroups; no normal-closure rank is substituted for ordinary generation.',
        'Empty tuples, trivial groups and zero-cost certificates are handled without extra finite or soluble hypotheses.',
    ],
    'exact_preserved_base_plus_extension': True,
    'unchanged_adapter_source_policy': 'pass',
    'corrections_requested': [],
    'compiler_executed': False,
    'kernel_checked': False,
    'actual_axiom_reports_observed': False,
    'remaining': [
        'Pinned compiler elaboration and actual axiom reports.',
        'Equivariant transport/pullback of layer certificates through the actual subgroup images used by orbit and block decompositions.',
        'Construction of the elementary abelian normal filtration and induced-module layers.',
        'A proved induced-submodule generator bound and its quantitative certificate cost.',
    ],
}
out = root / 'resume2-large-orbit-series-review/REVIEW.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'review': str(out.relative_to(root)), 'sha256': hashlib.sha256(out.read_bytes()).hexdigest(), 'bytes': out.stat().st_size, 'verdict': report['verdict']}))
