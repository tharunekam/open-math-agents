from pathlib import Path
import hashlib
import importlib.util
import json
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
def digest(b):
    return hashlib.sha256(b).hexdigest()

dep_specs = [
    ('fleet_w06_w10/continuation/concrete_history_schedule/ConcreteHistorySchedule.lean', '34d33e726ff94b9d4ecade789255471c174d5f7852d0456c0d91f2251033f4ae', False,
     'All four source declarations clean in actual run 46365944251; final guard repair awaits a later complete helper acceptance.'),
    ('fleet_w06_w10/continuation/h2_budget/H2LoadBudget.lean', '03a3d8991235fbdc9d9839d2aedc7be8c2cb43f14b3614c9c38a2b1f42d840cd', True,
     'Four declarations kernel checked in actual run 46357744652.'),
    ('continuation/h2-test-budget/H2TestBudget.append.lean', 'f25970e10aa249a1505262def602dc121edb8d51243ab6adcb06b5c9580f47fc', False,
     'Actual run 46365944251 arithmetic repair independently reviewed; repaired source remains pending compiler acceptance.'),
    ('fleet_w06_w10/continuation/frozen_tests/FrozenTestHistory.append.lean', 'c4e35cf91c44e4788ce5c056f97998414c4b43833a5cdba25c31a571d915a3bf', False,
     'Four declarations and all literal guards kernel checked in actual run 46365944251.'),
    ('continuation/h2-history-loads/H2HistoryLoads.append.lean', 'aacfe429c76a6ee600314bd6bac63bc1269ac7270ca04fe442cfab59743ae322', False,
     'Four concrete history-load proof attempts; independent review/actual compilation tracked by root.'),
    ('fleet_w01_w05/h2-credit-continuation/H2CreditTotals.lean', '3cc9fcf728a7b0ea38aba336a9cea9416eb632aa05e80d7cb0b53d84e79c0d3a', True,
     'Two credit-total declarations kernel checked in actual run 46360777107.'),
    ('fleet_w06_w10/continuation/credit_prefixes/FrozenCreditPrefixes.append.lean', '27eaa0fac86ff8c14128f910927b9c13ae1a96e8d2635e51a40b20373ab6d2cd', False,
     'Five complete attempts independently reviewed PASS by root; compilation pending.'),
]
parts = []
dependencies = []
for path, expected, strip_import, evidence in dep_specs:
    b = (ROOT / path).read_bytes()
    assert digest(b) == expected, (path, digest(b), expected)
    normalized = b
    transform = 'identity'
    if strip_import:
        assert normalized.startswith(b'import Mathlib\n'), path
        normalized = normalized[len(b'import Mathlib\n'):]
        transform = 'Remove exactly the leading duplicate import Mathlib line.'
    parts.append(normalized)
    dependencies.append({'path': path, 'sha256': expected, 'bytes': len(b),
                         'normalized_sha256': digest(normalized), 'transformation': transform,
                         'evidence_at_freeze': evidence})
append = (HERE / 'H2ConcreteAccounting.append.lean').read_bytes()
source = b'\n\n'.join(parts + [append])
guard = (HERE / 'H2ConcreteAccounting.guard.lean').read_bytes()
map_bytes = (HERE / 'declarations.json').read_bytes()
declarations = json.loads(map_bytes)
verifier_path = ROOT / 'continuation/w06-runner/research/math-fleet/workers/w06/helper-verifier/verify.py'
spec = importlib.util.spec_from_file_location('fleet_accounting_pure_verifier', verifier_path)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
assembled, audit = module.assembled_bytes({'declarations': declarations}, source, guard)
(HERE / 'H2ConcreteAccounting.lean').write_bytes(source)
intake = HERE / 'verifier-input'
intake.mkdir(exist_ok=True)
for name, data in [('source.lean', source), ('guard.lean', guard), ('declarations.json', map_bytes),
                   ('assembled.lean', assembled), ('axiom-commands.lean', audit)]:
    (intake / name).write_bytes(data)

def headers(raw):
    text = raw.decode()
    return {name: digest(header.encode()) for name, header in
            re.findall(r'^(?:theorem)\s+([A-Za-z0-9_]+)(.*?)(?= := by\n)', text, flags=re.M | re.S)}

freeze = {
    'status': 'complete_attempt_uncompiled_awaiting_independent_review',
    'scope': 'tharunekam/open-math-agents; local complementary w06 accounting packet only',
    'append_sha256': digest(append), 'append_bytes': len(append),
    'source_sha256': digest(source), 'source_bytes': len(source),
    'guard_sha256': digest(guard), 'guard_bytes': len(guard),
    'map_sha256': digest(map_bytes), 'assembled_sha256': digest(assembled),
    'audit_sha256': digest(audit), 'expected_paired_axiom_reports': len(declarations) * 2,
    'declarations': declarations, 'dependencies': dependencies,
    'assembly': 'Join normalized dependency bytes in the listed order, then append bytes, with exactly two newline bytes between components. No proof edits, import invention, or print-command stripping occurs in these components.',
    'pure_adapter_path': str(verifier_path.relative_to(ROOT)),
    'pure_adapter_sha256': digest(verifier_path.read_bytes()),
    'adapter_policy': 'PASS', 'compiler_invocations': 0,
    'source_header_sha256': headers(append), 'guard_header_sha256': headers(guard),
    'guard_expansion': 'Explicit literal let-bound U, Ch, L, a, C, inc formulas; raw sum test type; all four ValidHistory clauses; literal assignment and initial exponential sum.',
    'boundary': 'Accounting only. No nonempty legal matching pool, small-increment/mean premise, full schedule, embedding, or H2 conclusion is assumed or proved here.'
}
(HERE / 'SOURCE_FREEZE.json').write_text(json.dumps(freeze, indent=2) + '\n')
for name in ['H2ConcreteAccounting.append.lean', 'H2ConcreteAccounting.lean',
             'H2ConcreteAccounting.guard.lean', 'declarations.json', 'SOURCE_FREEZE.json']:
    b = (HERE / name).read_bytes()
    print(digest(b), len(b), name)
print('assembled', digest(assembled), len(assembled))
print('adapter_policy PASS; compiler_invocations 0; paired_reports_expected', len(declarations) * 2)
