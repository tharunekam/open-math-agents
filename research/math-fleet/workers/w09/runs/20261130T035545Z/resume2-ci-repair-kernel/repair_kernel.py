import datetime
import difflib
import hashlib
import importlib.util
import json
import re
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
evidence = root / 'resume2-ci-46372248995/evidence/bounded-orbit-kernel-lift-counting'
out = root / 'resume2-ci-repair-kernel'
original = (evidence / 'source.lean').read_text()
guard = (evidence / 'guard.lean').read_bytes()
assert hashlib.sha256(original.encode()).hexdigest() == '9e98d91b0311de3e3573fc33d8e0f74109069c2f9321257e79bfa64e14148974'
assert hashlib.sha256(guard).hexdigest() == '1f8fb553a0932223530d7adda314214e39944282609b8aec7b210651a2897ee5'
assert original.count('Subgroup.closure_le.mpr') == 4
assert original.count('(le_sup_left hker) (le_sup_right hl)') == 1
source = original.replace('Subgroup.closure_le.mpr', '(Subgroup.closure_le _).mpr').replace('(le_sup_left hker) (le_sup_right hl)', '(Subgroup.mem_sup_left hker) (Subgroup.mem_sup_right hl)')
headers = lambda text: re.findall(r'(?ms)^theorem\s+.*?\s:=\sby', text)
assert headers(original) == headers(source) and len(headers(source)) == 12
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
spec = importlib.util.spec_from_file_location('kernel_repair_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source.encode(), 'source')
adapter.check_source_policy(guard, 'guard')
(out / 'KernelLiftCounting.lean').write_text(source)
(out / 'KernelLiftCounting.guard.lean').write_bytes(guard)
(out / 'REPAIR.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True), source.splitlines(True), fromfile='original/KernelLiftCounting.lean', tofile='repaired/KernelLiftCounting.lean')))
report = {
    'repository': 'tharunekam/open-math-agents', 'created_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'actual_run_id': 46372248995, 'actual_job_id': 141695605922,
    'source_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'original_sha256': hashlib.sha256(original.encode()).hexdigest(),
    'guard_sha256': hashlib.sha256(guard).hexdigest(),
    'all_12_theorem_headers_exactly_unchanged': True, 'guard_bytes_exactly_unchanged': True,
    'proof_edits': {'closure_explicit_subgroup_argument': 4, 'subgroup_specific_membership_inclusions': 2},
    'primary_api_source': 'https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Group/Subgroup/Lattice.lean',
    'source_policy': 'pass', 'independent_review': 'pending', 'repair_kernel_checked': False,
}
(out / 'REPAIR.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report))
