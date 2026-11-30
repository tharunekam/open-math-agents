import datetime
import hashlib
import importlib.util
import json
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
folder = root / 'resume2-container-order'
base = (root / 'resume2-labelled-orbit-containers/LabelledOrbitContainers.lean').read_bytes()
arithmetic = (folder / 'AffineOrderArithmetic.lean').read_bytes()
extension = (folder / 'ContainerOrder.inc').read_bytes()
source = (folder / 'ContainerOrder.lean').read_bytes()
assert hashlib.sha256(base).hexdigest() == '7eacdf8cb79441ead7d62f02d950bd86ab5f39074ee97ed4bb045d0a45caaafd'
assert hashlib.sha256(arithmetic).hexdigest() == 'b24b96ed83a9bf709cd8c8930a3506093910401f2b3c61d1912a912a4b1e38b1'
assert hashlib.sha256(extension).hexdigest() == '8f93696e317d898b3e548f9ddae90c0e7c867de71b9d316f13ffc6745340544f'
assert hashlib.sha256(source).hexdigest() == '4349807139c40fa744a7fa34eba4d6c1f7dab095a2827a531e3f6329d2c163ae'
body = lambda b: b.decode().removeprefix('import Mathlib\n').strip()
assert source == ('import Mathlib\n\n' + '\n\n'.join(map(body, [base, arithmetic, extension])) + '\n').encode()
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
assert hashlib.sha256(adapter_path.read_bytes()).hexdigest() == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
spec = importlib.util.spec_from_file_location('order_review_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source, 'source')
report = {
    'schema_version': 1, 'repository': 'tharunekam/open-math-agents',
    'reviewer': '/root', 'source_author': '/root/repository_scope_audit', 'independent': True,
    'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'verdict': 'pass_mathematics_and_lean_source_review_only',
    'source_sha256': hashlib.sha256(source).hexdigest(), 'source_bytes': len(source),
    'extension_sha256': hashlib.sha256(extension).hexdigest(),
    'public_theorems_read': 12, 'private_theorems_read': 2,
    'exact_dependency_assembly': True,
    'mathematical_checks': [
        'The actual subgroup-map surjection bounds image cardinality and supplies its finite instance.',
        'Affine elements inject into their translation vector and linear part; bounding all linear automorphisms requires no soluble-linear-order assumption.',
        'The finite vector-space cardinal formula and independently reviewed arithmetic give the affine order bound even in dimension zero.',
        'The actual wreath parameter space surjects onto the defined concrete wreath subgroup, including empty action domains.',
        'The degree-chain induction uses positive factors to justify subtraction and the exact exponent identity (q-1)s+(s-1)=qs-1.',
        'The empty chain has its actual singleton action and subgroup cardinality at most one.',
        'The actual product-container surjection and the exact sum of fibre cardinalities yield the labelled order bound 4^n.',
        'Same-orbit coverage supplies an actual containing group for each soluble D; injective inclusion then bounds its cardinality.',
        'The final real exponent 2*n is obtained by casting the natural order bound and rewriting positive real powers.',
        'No Dixon theorem, global soluble-order premise, large-orbit theorem, or positive-degree assumption is introduced.',
    ],
    'corrections_requested': [], 'unchanged_source_policy': 'pass',
    'compiler_executed_for_this_bundle': False, 'kernel_checked': False,
    'remaining': ['Repair known foundational dependency compiler failures and compile this exact group-order extension in a checked dependency bundle.'],
}
out = root / 'resume2-container-order-review/REVIEW.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'path': str(out.relative_to(root)), 'sha256': hashlib.sha256(out.read_bytes()).hexdigest()}))
