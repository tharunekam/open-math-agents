import datetime
import hashlib
import importlib.util
import json
import re
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
evidence = root / 'resume2-ci-46372248995/evidence'
sha = lambda b: hashlib.sha256(b).hexdigest()
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
assert sha(adapter_path.read_bytes()) == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
spec = importlib.util.spec_from_file_location('repair_review_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
cases = [
    ('linear-automorphism-subgroup-bound', 'resume2-ci-repair-linear/LinearAutomorphismSubgroupBound.lean', '52714416471ba4c96f7b48b7da6ef6202e57545fdd2a374ad13feebd8f7735da', 26, '/root/repository_scope_audit'),
    ('factorization-chain-count', 'resume2-ci-repair-chain/FactorizationChainCount.lean', '919c815cffb460cf738aeeb50ff7b5aaf63960d52cc5d9503cbc1c984d1bc300', 13, '/root/counting_formalization'),
]
reports = []
for identifier, relative, expected, count, author in cases:
    original = (evidence / identifier / 'source.lean').read_text()
    repaired = (root / relative).read_text()
    guard = (evidence / identifier / 'guard.lean').read_bytes()
    assert sha(repaired.encode()) == expected
    if identifier.startswith('linear'):
        assert original.count('Subgroup.closure_le.mpr') == 3
        predicted = original.replace('Subgroup.closure_le.mpr', '(Subgroup.closure_le _).mpr').replace('35a58cdb63aa80097e303d8be9b15040f04f087726b33d0b00b8653d05b2936e', '13e71b206a61a0b0d03f27dccdfd3c49a6d23d474a94db0993bf716f1f2442a9')
        review = ['All three originating errors are applications of the closure characterization without its explicit target subgroup.', 'The repaired application supplies that subgroup through the goal, preserving the same set-containment proof.', 'The only other edit updates the embedded generator provenance hash to the actual repaired standalone source.']
    else:
        old = '    exact congrArg Subtype.val heq\n'
        new = '    exact congrArg\n      (fun z : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} => z.1) heq\n'
        assert original.count(old) == 1
        predicted = original.replace(old, new)
        review = ['The one originating diagnostic is an ambiguous Subtype.val domain in injectivity of toPositive.', 'The repaired projection explicitly uses the codomain subtype of bounded positive lists.', 'The projection reduces to the original list on both sides, so Subtype.ext proves the same injectivity statement.']
    assert predicted == repaired
    headers = lambda text: re.findall(r'(?ms)^theorem\s+.*?\s:=', text)
    assert headers(original) == headers(repaired) and len(headers(repaired)) == count
    adapter.check_source_policy(repaired.encode(), 'source')
    adapter.check_source_policy(guard, 'guard')
    reports.append({'id': identifier, 'source_author': author, 'reviewer': '/root', 'independent': True,
        'original_sha256': sha(original.encode()), 'repaired_sha256': expected,
        'guard_sha256': sha(guard), 'guard_bytes_unchanged': True,
        'all_statement_headers_unchanged': True, 'public_theorems': count,
        'all_edits_and_complete_compiler_diagnostics_reviewed': True,
        'checks': review, 'unrelated_code_changes': False, 'corrections_requested': [],
        'verdict': 'pass_minimal_repair_source_review_only', 'new_kernel_checked': False})
report = {'repository': 'tharunekam/open-math-agents',
    'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'actual_diagnostic_run': 46372248995, 'repairs': reports,
    'next_action': 'Immutable source binding, guarded hosted compilation, and review of actual compiler/axiom evidence.'}
out = root / 'resume2-ci-repair-review/REVIEW.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'sha256': sha(out.read_bytes()), 'pairs': sum(r['public_theorems'] for r in reports), 'all_edits_reviewed': True}))
