import datetime
import difflib
import hashlib
import importlib.util
import json
import re
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
evidence = root / 'resume2-ci-46376628678/evidence/container-order-arithmetic'
here = root / 'resume2-ci-repair-order-arithmetic'
original = (evidence / 'source.lean').read_text()
assert hashlib.sha256(original.encode()).hexdigest() == 'b24b96ed83a9bf709cd8c8930a3506093910401f2b3c61d1912a912a4b1e38b1'
old = '    _ = 2 ^ ((p - 1) * (d * (d + 1))) := by rw [pow_mul]\n'
new = '    _ = 2 ^ ((p - 1) * (d * (d + 1))) :=\n      (pow_mul 2 (p - 1) (d * (d + 1))).symm\n'
assert original.count(old) == 1
source = original.replace(old, new)
headers = lambda text: re.findall(r'(?ms)^theorem\s+.*?\s:=', text)
assert headers(original) == headers(source) and len(headers(source)) == 6
guard = (evidence / 'guard.lean').read_bytes()
assert hashlib.sha256(guard).hexdigest() == '7284a0bb845bd30db6b28f96bd2154883e9c75b41d1d56812f42f262573a8040'
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
spec = importlib.util.spec_from_file_location('arithmetic_repair_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source.encode(), 'source')
adapter.check_source_policy(guard, 'guard')
(here / 'AffineOrderArithmetic.lean').write_text(source)
(here / 'AffineOrderArithmetic.guard.lean').write_bytes(guard)
(here / 'REPAIR.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True), source.splitlines(True), fromfile='original/AffineOrderArithmetic.lean', tofile='repair/AffineOrderArithmetic.lean')))
report = {'repository': 'tharunekam/open-math-agents', 'created_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'actual_run': 46376628678, 'actual_job': 141707149200,
    'original_sha256': hashlib.sha256(original.encode()).hexdigest(),
    'repaired_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'guard_sha256': hashlib.sha256(guard).hexdigest(),
    'complete_diagnostic': 'The generic rw [pow_mul] expands the inner product exponent first and leaves a nested-power goal.',
    'repair': 'Apply the exact symmetric pow_mul identity with base2 and explicit exponents p-1 and d*(d+1).',
    'proof_expression_replacements': 1, 'all_six_statement_headers_unchanged': True,
    'all_other_source_bytes_unchanged': True, 'guard_bytes_unchanged': True,
    'source_policy': 'pass', 'independent_review': 'pending', 'new_kernel_checked': False}
(here / 'REPAIR.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report))
