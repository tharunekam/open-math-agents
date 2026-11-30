import datetime
import hashlib
import importlib.util
import json
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
base = (root / 'resume2-orbit-support-split/OrbitSupportSplit.lean').read_bytes()
extension = (root / 'resume2-support-relabelling/SupportRelabelling.inc').read_bytes()
source = (root / 'resume2-support-relabelling/SupportRelabelling.lean').read_bytes()
assert hashlib.sha256(base).hexdigest() == 'fa8478a47e3fdafb8120adcb457bb9dce97fed7bb5d48a9ecd2be98142cfe185'
assert hashlib.sha256(extension).hexdigest() == '205ee236883ba31848ef36f8ae4362906239c09dee433913da63251fb3d66b5d'
assert hashlib.sha256(source).hexdigest() == '5935e1e81df3a5a344bb5bbd8170cbd9080a6319dabba63405bacb59bd2558c9'
expected = ('import Mathlib\n\n' + base.decode().removeprefix('import Mathlib\n').strip() + '\n\n' + extension.decode().strip() + '\n').encode()
assert source == expected
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
assert hashlib.sha256(adapter_path.read_bytes()).hexdigest() == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
spec = importlib.util.spec_from_file_location('relabelling_review_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source, 'source')
report = {
    'schema_version': 1, 'repository': 'tharunekam/open-math-agents',
    'reviewer': '/root', 'source_author': '/root/repository_scope_audit', 'independent': True,
    'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'verdict': 'pass_mathematics_and_lean_source_review_only',
    'source': {'sha256': hashlib.sha256(source).hexdigest(), 'bytes': len(source)},
    'extension': {'sha256': hashlib.sha256(extension).hexdigest(), 'bytes': len(extension), 'public_theorems': 10},
    'all_new_bodies_read': True,
    'exact_dependency_assembly': True,
    'mathematical_checks': [
        'A bijective homomorphism induces a bijection on actual subgroup types by direct map/comap witnesses.',
        'Injective coordinate homomorphisms preserve both group cardinality and subgroup-type cardinality through their actual ranges.',
        'The coordinate orbit equivalence has the correct conjugation direction: x is sent to e(x), and the inverse uses e.symm.',
        'Finite labels exist even for an empty support; no positive-degree assumption is used.',
        'The exact H2 premise on Fin m transports to the actual small support with m equal to its cardinality.',
        'The order theorem remains an explicit independent input; multiplying its two actual-support estimates uses the proved degree sum.',
        'The final count preserves precisely the same-orbit subgroup type and restricts generation to actual large-orbit images.',
        'No nonnegativity assumption on g is introduced, and n=0 or an empty support does not require a fictitious point.',
    ],
    'corrections_requested': [], 'unchanged_adapter_source_policy': 'pass',
    'compiler_executed': False, 'kernel_checked': False, 'actual_axiom_reports_observed': False,
    'remaining': ['Actual pinned compilation.', 'Supply a proved soluble permutation-order theorem.', 'Supply the actual large-orbit short ordinary generating-tuple theorem.'],
}
out = root / 'resume2-support-relabelling-review/REVIEW.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'path': str(out.relative_to(root)), 'sha256': hashlib.sha256(out.read_bytes()).hexdigest(), 'bytes': out.stat().st_size}))
