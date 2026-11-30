"""Prepare an owner-branch entrypoint; preserve every proof-checking function."""
import ast
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
packet = root / 'resume2-worker-verifier'
deployment = packet / 'deployment'
prefix = 'research/math-fleet/workers/w09/verification'
directory = deployment / prefix
directory.mkdir(parents=True, exist_ok=True)
old_adapter = (root / 'resume2-helper-request/adapter/verify.py').read_text()
assert hashlib.sha256(old_adapter.encode()).hexdigest() == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
old_workflow = (root / 'resume2-structural-final-review/workflow.deployed.snapshot.yml').read_text()
adapter = old_adapter
relocations = {
    'BRANCH = "refs/heads/research/math-fleet/w10"': 'BRANCH = "refs/heads/research/math-fleet/w09"',
    'PREFIX = "research/math-fleet/helper-verifier/"': 'PREFIX = "research/math-fleet/workers/w09/verification/"',
    'WORKFLOW_PATH = ".github/workflows/math-fleet-helper.yml"': 'WORKFLOW_PATH = ".github/workflows/math-fleet-helper-w09.yml"',
}
for before, after in relocations.items():
    assert adapter.count(before) == 1
    adapter = adapter.replace(before, after)
old_ast, new_ast = ast.parse(old_adapter), ast.parse(adapter)
changed_assignments = []
assert len(old_ast.body) == len(new_ast.body)
for before, after in zip(old_ast.body, new_ast.body):
    if ast.dump(before) != ast.dump(after):
        assert isinstance(before, ast.Assign) and isinstance(after, ast.Assign)
        assert len(before.targets) == 1 and isinstance(before.targets[0], ast.Name)
        name = before.targets[0].id
        assert name in {'BRANCH', 'PREFIX', 'WORKFLOW_PATH'}
        assert ast.dump(before.targets[0]) == ast.dump(after.targets[0])
        changed_assignments.append(name)
assert set(changed_assignments) == {'BRANCH', 'PREFIX', 'WORKFLOW_PATH'}
(directory / 'verify.py').write_text(adapter)
workflow = old_workflow
workflow = workflow.replace('name: math-fleet-helper\n', 'name: math-fleet-helper-w09\n', 1)
workflow = workflow.replace('run-name: "Math fleet helper verification ', 'run-name: "W09 helper verification ', 1)
workflow = workflow.replace('research/math-fleet/w10', 'research/math-fleet/w09')
workflow = workflow.replace('.github/workflows/math-fleet-helper.yml', '.github/workflows/math-fleet-helper-w09.yml')
workflow = workflow.replace('research/math-fleet/helper-verifier', prefix)
workflow = workflow.replace('name: math-fleet-helper-evidence-', 'name: math-fleet-helper-w09-evidence-', 1)
assert 'group: math-fleet-verify' in workflow
assert 'contents: read' in workflow and 'contents: write' not in workflow
assert 'actions/cache/save' not in workflow and 'restore-keys:' not in workflow
assert workflow.count('persist-credentials: false') == 2
workflow_path = deployment / '.github/workflows/math-fleet-helper-w09.yml'
workflow_path.parent.mkdir(parents=True, exist_ok=True)
workflow_path.write_text(workflow)
tests = (packet / 'original/test_verify.py').read_text()
assert tests.count('TEST_ROOT = MODULE.resolve().parents[3]') == 1
tests = tests.replace('TEST_ROOT = MODULE.resolve().parents[3]', 'TEST_ROOT = MODULE.resolve().parents[5]')
(directory / 'test_verify.py').write_text(tests)
for name in ['runtime-pin-evidence.json', 'request.json']:
    (directory / name).write_bytes((packet / 'original' / name).read_bytes())
assert hashlib.sha256((directory / 'request.json').read_bytes()).hexdigest() == '4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999'
spec = importlib.util.spec_from_file_location('w09_candidate', directory / 'verify.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
request = runner.validate_request((directory / 'request.json').read_bytes())
assert runner.verification_key(request) == '95af2b667e252a69f2a12294c4fb9b934e823ffbc889c22ef349fe32e75d2dc3'
diffs = ''.join(difflib.unified_diff(old_adapter.splitlines(True), adapter.splitlines(True), fromfile='original/verify.py', tofile=prefix + '/verify.py'))
diffs += ''.join(difflib.unified_diff(old_workflow.splitlines(True), workflow.splitlines(True), fromfile='original/workflow.yml', tofile='.github/workflows/math-fleet-helper-w09.yml'))
diffs += ''.join(difflib.unified_diff((packet / 'original/test_verify.py').read_text().splitlines(True), tests.splitlines(True), fromfile='original/test_verify.py', tofile=prefix + '/test_verify.py'))
(packet / 'RELOCATION.diff').write_text(diffs)
entries = []
for path in sorted(deployment.rglob('*')):
    if path.is_file() and '__pycache__' not in path.parts:
        data = path.read_bytes()
        entries.append({'path': str(path.relative_to(deployment)), 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(), 'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()})
report = {
    'repository': 'tharunekam/open-math-agents',
    'status': 'candidate_owner_branch_entrypoint_independent_review_required',
    'owner': 'w09', 'branch': 'research/math-fleet/w09',
    'source_adapter_sha256': hashlib.sha256(old_adapter.encode()).hexdigest(),
    'changed_adapter_assignments': changed_assignments,
    'all_functions_and_classes_ast_identical': True,
    'proof_policy_runtime_pins_limits_and_axiom_policy_unchanged': True,
    'shared_concurrency_group': 'math-fleet-verify',
    'changes_live_w10_branch_or_request': False,
    'request_exactly_matches_pr17': True,
    'verification_key': runner.verification_key(request),
    'actual_lean_run': False,
    'official_checker_modified_or_executed': False,
    'files': entries,
}
(packet / 'CANDIDATE.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'files': len(entries), 'adapter_sha256': hashlib.sha256(adapter.encode()).hexdigest(), 'workflow_sha256': hashlib.sha256(workflow.encode()).hexdigest(), 'request_key': report['verification_key'], 'all_functions_ast_identical': True}))
