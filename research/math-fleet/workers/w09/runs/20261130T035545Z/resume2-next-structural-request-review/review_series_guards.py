import datetime
import hashlib
import importlib.util
import json
import re
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
source = (root / 'resume2-elementary-series/ElementaryNormalSeries.lean').read_bytes()
assert hashlib.sha256(source).hexdigest() == '323239183d7a315301f24a8db30919d58999d9ac18f44465d1c09351085d1869'
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
spec = importlib.util.spec_from_file_location('series_guard_review_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
records = []
names = []
for kind, count, expected in [
    ('theorems', 31, '6803da5ba89ac228a06c304193322bb98d1598f0e456896df4328f8865a821dc'),
    ('definitions', 11, '774ccc417f6fe2c11dfe7d94fdea2b40f6940b8b7e7b98a92757952565e09b8a'),
]:
    path = root / ('resume2-next-structural-request/guards/ElementaryNormalSeries.' + kind + '.guard.lean')
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected
    declarations = json.loads((root / ('resume2-next-structural-request/ElementaryNormalSeries.' + kind + '.declarations.json')).read_text())
    if isinstance(declarations, dict): declarations = declarations['declarations']
    assert len(declarations) == count
    assert len(re.findall(r'^(?:noncomputable )?(?:theorem|def)\s+', raw.decode(), re.M)) == count
    assert all(('_root_.' + d['name']) in raw.decode() for d in declarations)
    names.extend(d[k] for d in declarations for k in ['name', 'guard_name'])
    adapter.check_source_policy(raw, 'guard')
    records.append({'kind': kind, 'sha256': expected, 'pairs': count, 'bytes': len(raw), 'all_expanded_full_types_read': True})
assert len(names) == len(set(names)) == 84
report = {'repository': 'tharunekam/open-math-agents', 'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root', 'guard_author': '/root/counting_formalization', 'independent': True,
    'source_sha256': hashlib.sha256(source).hexdigest(), 'guards': records,
    'verdict': 'pass_complete_guard_type_source_review_only', 'selected_pairs': 42, 'expected_actual_reports': 84,
    'checks': ['All31 theorem guards retain the complete original hypotheses and conclusions, including the three reused dependency theorems.',
        'Inherited group universes and instances are explicitly generalized without adding finite or nontrivial assumptions.',
        'Actual quotient normality letI terms are retained in commutativity and power statements.',
        'The prime and dimension projections are root-qualified versions of the exact stored fields.',
        'All11 constructive definitions have data-valued def guards with exact types; the three original noncomputable declarations remain noncomputable.',
        'Chain concatenation and pullback preserve the exact indexed endpoints, dimension sum order, and factor-order product order.',
        'Canonical dimension definitions do not acquire an unwarranted finiteness hypothesis.',
        'All42 root-qualified references and argument orders were inspected; all84 requested source/guard report names are distinct.'],
    'corrections_requested': [], 'kernel_checked': False, 'actual_compiler_reports': False}
out = root / 'resume2-next-structural-request-review/ELEMENTARY_GUARD_REVIEW.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'sha256': hashlib.sha256(out.read_bytes()).hexdigest(), 'pairs': 42, 'reports': 84}))
