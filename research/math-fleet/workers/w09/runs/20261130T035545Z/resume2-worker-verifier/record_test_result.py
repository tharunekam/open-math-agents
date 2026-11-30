import hashlib
import json
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d/resume2-worker-verifier')
candidate = json.loads((root / 'CANDIDATE.json').read_text())
report = {
    'repository': 'tharunekam/open-math-agents',
    'record_kind': 'root_record_of_observed_exec_command_result',
    'command': 'python -I -m unittest discover -s /workspace/scratch/3918fc265f7d/resume2-worker-verifier/deployment/research/math-fleet/workers/w09/verification -p test_verify.py -v',
    'observed_at_utc': '2026-11-30T07:05:26Z',
    'tool_exit_code': 0, 'unittest_tests_run': 28,
    'unittest_elapsed_seconds': 0.058, 'unittest_terminal_result': 'OK',
    'all_tests_passed': True,
    'suite_scope': 'Original deployed adapter contract suite, with only TEST_ROOT directory-depth relocation from parents[3] to parents[5].',
    'bound_files': candidate['files'],
    'candidate_sha256': hashlib.sha256((root / 'CANDIDATE.json').read_bytes()).hexdigest(),
    'actual_lean_compilation': False,
    'mathematical_acceptance': False,
    'note': 'The complete verbose test output was returned by the actual execution tool; this JSON records that observed result and binds the unchanged files. It is not a generated compiler log or simulated Lean verdict.',
}
out = root / 'ROOT_TEST_RUN.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'path': str(out), 'sha256': hashlib.sha256(out.read_bytes()).hexdigest()}))
