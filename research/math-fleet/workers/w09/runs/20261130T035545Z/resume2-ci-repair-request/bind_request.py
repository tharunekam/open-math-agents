"""Bind the reviewed repair batch to an actual published input commit."""
import argparse
import datetime
import hashlib
import importlib.util
import json
import re
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument('--input-commit', required=True)
args = parser.parse_args()
assert re.fullmatch('[0-9a-f]{40}', args.input_commit)
root = Path('/workspace/scratch/3918fc265f7d')
here = root / 'resume2-ci-repair-request'
prefix = 'research/math-fleet/workers/w09/runs/20261130T035545Z/'
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
assert hashlib.sha256(adapter_path.read_bytes()).hexdigest() == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
spec = importlib.util.spec_from_file_location('repair_batch_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
original = json.loads((root / 'resume2-ci-46372248995/evidence/request.json').read_text())
helpers = original['helpers'][:3]
new_sources = [
    ('resume2-ci-repair-kernel/KernelLiftCounting.lean', '970e64b20a3b86c67eb310a60d90d597dfa2758ebd998eb5ded446ba90902133'),
    ('resume2-ci-repair-linear/LinearAutomorphismSubgroupBound.lean', '52714416471ba4c96f7b48b7da6ef6202e57545fdd2a374ad13feebd8f7735da'),
    ('resume2-ci-repair-chain/FactorizationChainCount.lean', '919c815cffb460cf738aeeb50ff7b5aaf63960d52cc5d9503cbc1c984d1bc300'),
]
def reference(relative):
    data = (root / relative).read_bytes()
    return {'commit': args.input_commit, 'path': prefix + relative,
            'git_blob': adapter.blob_id(data), 'sha256': adapter.digest(data)}
for helper, (path, expected) in zip(helpers, new_sources, strict=True):
    helper['source'] = reference(path)
    assert helper['source']['sha256'] == expected
    old_guard = dict(helper['guard'])
    helper['guard'] = reference(old_guard['path'].removeprefix(prefix))
    assert helper['guard']['sha256'] == old_guard['sha256']
    assert helper['guard']['git_blob'] == old_guard['git_blob']
arithmetic_names = ['succ_le_two_pow', 'le_two_pow_pred', 'geometric_identity', 'quadratic_le_two_geometric', 'affine_exponent_le', 'affine_parameter_bound']
helpers.append({'id': 'container-order-arithmetic',
    'source': reference('resume2-container-order/AffineOrderArithmetic.lean'),
    'guard': reference('resume2-ci-repair-request/guards/AffineOrderArithmetic.guard.lean'),
    'declarations': [{'name': 'ContainerOrderArithmetic.' + n, 'guard_name': 'OMA.Research.ContainerOrderArithmetic.Guards.' + n} for n in arithmetic_names]})
assert helpers[-1]['source']['sha256'] == 'b24b96ed83a9bf709cd8c8930a3506093910401f2b3c61d1912a912a4b1e38b1'
assert helpers[-1]['guard']['sha256'] == '7284a0bb845bd30db6b28f96bd2154883e9c75b41d1d56812f42f262573a8040'
request = {'schema_version': 1, 'request_id': 'w09-ci-repair-plus-order-arithmetic-20261130',
    'purpose': 'kernel_helper', 'source_repository': 'tharunekam/open-math-agents', 'helpers': helpers}
raw = (json.dumps(request, indent=2) + '\n').encode()
validated = adapter.validate_request(raw)
key = adapter.verification_key(validated)
summary = []
all_names = []
total_bytes = 0
for helper in helpers:
    data = {role: (root / helper[role]['path'].removeprefix(prefix)).read_bytes() for role in ['source', 'guard']}
    assembled, audit = adapter.assembled_bytes(helper, data['source'], data['guard'])
    total_bytes += sum(map(len, data.values()))
    names = [d[k] for d in helper['declarations'] for k in ['name', 'guard_name']]
    all_names.extend(names)
    summary.append({'id': helper['id'], 'pairs': len(helper['declarations']), 'source': helper['source'], 'guard': helper['guard'],
        'assembled_sha256': adapter.digest(assembled), 'assembled_bytes': len(assembled), 'audit_sha256': adapter.digest(audit)})
    (here / (helper['id'] + '.assembled.lean')).write_bytes(assembled)
assert len(all_names) == len(set(all_names)) == 114
assert total_bytes <= adapter.MAX_BATCH_BYTES
review_paths = ['resume2-ci-repair-review/REVIEW.json', 'resume2-ci-repair-kernel-review/REVIEW.json',
    'resume2-container-order-arithmetic-review/REVIEW.json', 'resume2-ci-repair-request-review/GUARD_REVIEW.json']
reviews = [{'path': p, 'sha256': adapter.digest((root / p).read_bytes())} for p in review_paths]
result = {'repository': 'tharunekam/open-math-agents', 'prepared_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'input_commit': args.input_commit, 'request_sha256': adapter.digest(raw), 'request_git_blob': adapter.blob_id(raw),
    'verification_key': key, 'request_bytes': len(raw), 'helpers': summary,
    'helper_count': 4, 'pairs': 57, 'expected_actual_reports': 114, 'total_source_guard_bytes': total_bytes,
    'adapter_sha256': adapter.digest(adapter_path.read_bytes()), 'source_and_guard_reviews': reviews,
    'previously_accepted_exponent_helper_excluded': True, 'repaired_helper_guard_bytes_unchanged': True,
    'actual_rerun_executed': False, 'kernel_checked': False,
    'independent_final_binding_review': 'pending', 'immutable_remote_readback': 'required_before_activation'}
(here / 'request.json').write_bytes(raw)
(here / 'PREFLIGHT.json').write_text(json.dumps(result, indent=2) + '\n')
(here / 'EXPECTED_AXIOM_NAMES.json').write_text(json.dumps(all_names, indent=2) + '\n')
print(json.dumps({k: result[k] for k in ['input_commit', 'request_sha256', 'request_git_blob', 'verification_key', 'helper_count', 'pairs', 'expected_actual_reports', 'request_bytes', 'total_source_guard_bytes']}))
