import datetime
import hashlib
import json
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d/resume2-ci-46372248995')
evidence = root / 'evidence'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(root / 'artifact.zip') == 'efae8a77dab515fddcb60cdde1041db25eed2da2d007bb2f6bdffb287aba1839'
checked = 0
for line in (evidence / 'SHA256SUMS').read_text().splitlines():
    expected, name = line.split(maxsplit=1)
    name = name.removeprefix('*').removeprefix('./').removeprefix('helper-evidence/')
    path = evidence / name
    assert '..' not in Path(name).parts and not Path(name).is_absolute()
    assert sha(path) == expected, name
    checked += 1
result = json.loads((evidence / 'result.json').read_text())
provenance = json.loads((evidence / 'provenance.json').read_text())
before = json.loads((evidence / 'environment.json').read_text())
after = json.loads((evidence / 'environment-after.json').read_text())
assert before == after
assert provenance['adapter_sha256'] == 'bfdcbde380edb187e134cda2a63f6e8626b109061b0fc788e37ac21750998c08'
assert result['verification_key'] == '95af2b667e252a69f2a12294c4fb9b934e823ffbc889c22ef349fe32e75d2dc3'
accepted = []
rejected = []
for helper, source in zip(result['helpers'], provenance['inputs'], strict=True):
    assert helper['id'] == source['id']
    directory = evidence / helper['id']
    assert sha(directory / 'source.lean') == source['source']['sha256']
    assert sha(directory / 'guard.lean') == source['guard']['sha256']
    assert sha(directory / 'assembled.lean') == source['assembled_sha256'] == helper['assembled_sha256']
    if helper['status'] == 'kernel_checked':
        assert helper['compiler_exit_code'] == 0 and helper['source_guard_bytes_verified']
        names = {d[key] for d in helper['declarations'] for key in ['name', 'guard_name']}
        assert names == set(helper['axioms'])
        for report in helper['axioms'].values():
            assert set(report['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
        accepted.append({'id': helper['id'], 'pairs': len(helper['declarations']), 'source_sha256': source['source']['sha256'], 'guard_sha256': source['guard']['sha256'], 'actual_axiom_reports': len(helper['axioms'])})
    else:
        assert helper['compiler_exit_code'] != 0
        rejected.append({'id': helper['id'], 'pairs': len(helper['declarations']), 'log_sha256': sha(directory / 'compile.log')})
receipt = {
    'repository': 'tharunekam/open-math-agents', 'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'run_id': 46372248995, 'job_id': 141695605922, 'artifact_id': 15355566876,
    'workflow_commit': result['workflow_commit'], 'verification_key': result['verification_key'],
    'artifact_sha256': sha(root / 'artifact.zip'), 'artifact_member_checksums_verified': checked,
    'compiler_and_dependencies_unchanged': True,
    'batch_status': result['status'], 'accepted_helpers': accepted, 'rejected_helpers': rejected,
    'catalog_acceptance': False, 'parent_H2_closed': False,
    'next_action': 'Repair rejected sources without weakening their theorem types or guards, publish new immutable bytes, then submit the repaired bounded batch.',
}
(root / 'RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
