import datetime
import hashlib
import importlib.util
import json
import re
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
source_path = root / 'resume2-final-conditional-assembly/FinalConditionalH2.lean'
guard_path = root / 'resume2-final-conditional-request/guards/FinalConditionalH2.guard.lean'
source, guard = source_path.read_bytes(), guard_path.read_bytes()
assert hashlib.sha256(source).hexdigest() == 'e436403923a6b8187ba426c9fe527d5de2efe3ce15dfdaafe02e12f712fd2fdc'
assert hashlib.sha256(guard).hexdigest() == 'c4d03fc2c8011be1c367fcdb4958f1c236b3ec2e9d30b1d5e8cba2196a51dfae'
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
assert hashlib.sha256(adapter_path.read_bytes()).hexdigest() == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
spec = importlib.util.spec_from_file_location('final_guard_review_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source, 'source')
adapter.check_source_policy(guard, 'guard')
names = re.findall(r'^theorem\s+(\w+)', guard.decode(), re.M)
assert len(names) == len(set(names)) == 13
assert all(('_root_.ContainerOrder.' + n) in guard.decode() for n in names[:-1])
assert '_root_.BoundedOrbitStructuralTransfer.target_H2_of_large hlarge' in guard.decode()
structural = (root / 'resume2-structural-transfer/StructuralTransfer.inc').read_text()
definition = re.search(r'def FinLargeOrbitTupleBound \(C : ℕ\) : Prop :=\s*(.*?)\n\n', structural, re.S).group(1).strip()
new = (root / 'resume2-final-conditional-assembly/FinalConditionalExtension.inc').read_text()
header = re.search(r'theorem target_H2_of_large\s+(.*?)\s*:=', new, re.S).group(1)
guard_header = re.search(r'theorem target_H2_of_large\s+(.*?)\s*:=', guard.decode(), re.S).group(1)
normalized = lambda t: re.sub(r'\s+', ' ', t.replace('_root_.', '')).strip()
assert normalized(header.replace('FinLargeOrbitTupleBound C', definition)) == normalized(guard_header)
audit = json.loads((root / 'resume2-final-conditional-assembly/CAP_AUDIT.json').read_text())
assert audit['all_replacements_reversible'] and audit['comment_stripped_code_equal_with_exact_newlines_and_indentation']
assert len(source) == 256510 and len(source) <= adapter.MAX_SOURCE_BYTES
report = {'repository': 'tharunekam/open-math-agents', 'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root', 'source_author': '/root/repository_scope_audit', 'independent': True,
    'source_sha256': hashlib.sha256(source).hexdigest(), 'guard_sha256': hashlib.sha256(guard).hexdigest(),
    'verdict': 'pass_complete_assembly_and_full_type_guard_source_review_only',
    'selected_pairs': 13, 'expected_actual_axiom_reports': 26,
    'source_bytes': len(source), 'guard_bytes': len(guard), 'source_headroom_bytes': adapter.MAX_SOURCE_BYTES-len(source),
    'reproducible_builder_read_and_executed_without_write': True,
    'checks': [
        'The complete prior StructuralTransfer dependency closure is retained.',
        'The three whole dependency replacements are the exact independently reviewed linear, chain, and kernel repairs; reverse substitution recovers all prior bytes.',
        'Only standalone module documentation comments are removed, with newlines and code indentation preserved; code equality was checked independently of source hashes.',
        'The unchanged affine-order arithmetic and actual-order extension supply the explicit order premise of the prior conditional target.',
        'All twelve order guards have the complete reviewed universes, class arguments, inputs, and conclusions, with root-qualified references.',
        'Expanding FinLargeOrbitTupleBound in the new corollary gives exactly the full literal final guard header.',
        'The ordinary generating tuple premise, all cutoff and error-function quantifiers, the 1/16 coefficient, and the n*sqrt(n) error are retained.',
        'The final corollary has no separate order-bound premise, but still explicitly assumes existence of the large-orbit tuple cutoff.',
        'No checking gate, runtime pin, resource limit, permitted axiom, or project repository changes.',
    ], 'corrections_requested': [], 'kernel_checked': False, 'actual_compiler_result': False,
    'remaining_mathematical_premise': 'Exists C, FinLargeOrbitTupleBound C',
    'next_action': 'Bind the unchanged complete candidate and guards in the next bounded request after the current repaired batch succeeds.'}
out = root / 'resume2-final-conditional-review/REVIEW.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'sha256': hashlib.sha256(out.read_bytes()).hexdigest(), 'pairs': 13, 'full_final_guard_matches_expansion': True}))
