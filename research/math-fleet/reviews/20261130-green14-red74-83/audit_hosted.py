"""Replay the preserved exact-source receipt bindings, without compiling Lean."""
from pathlib import Path
from hashlib import sha256, sha1
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent


def main():
    checks = []

    def check(label, condition):
        assert condition, label
        checks.append(label)

    receipt = json.loads((ROOT / 'HOSTED_RECEIPT.json').read_text())
    source = (ROOT / 'proof_snapshot.lean').read_bytes()
    check('exact_source_sha256', sha256(source).hexdigest() == receipt['proof_sha256'] ==
          '07e67395986fac248f2f0a615e10032744e4b123068799de1993ff3e71d15f33')
    blob = sha1(b'blob ' + str(len(source)).encode() + b'\0' + source).hexdigest()
    check('head_ci_merge_and_main_have_same_source', blob == receipt['proof_blob_at_head'] ==
          receipt['proof_blob_at_ci_merge'] == receipt['proof_blob_at_main_merge'] ==
          '4307fad8fbffdda72f12c125b6801e0b8f90bac4')
    raw = (ROOT / 'original-artifact.zip').read_bytes()
    check('artifact_digest', 'sha256:' + sha256(raw).hexdigest() == receipt['artifact']['digest'] ==
          'sha256:2a6a259baca0cd6b9fd253e991dc108694b631bdde8a2bc3dbeab4a8857fa971')
    check('artifact_byte_count', len(raw) == receipt['artifact']['size_in_bytes'] == 901)
    with zipfile.ZipFile(ROOT / 'original-artifact.zip') as archive:
        check('artifact_member_allowlist', sorted(archive.namelist()) == ['pr.txt', 'verdict.json'])
        for name in archive.namelist():
            check('exact_extracted_' + name, archive.read(name) == (ROOT / name).read_bytes())
    check('correct_pr', (ROOT / 'pr.txt').read_text().strip() == '38')
    verdict = json.loads((ROOT / 'verdict.json').read_text())
    target = 'Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1'
    namespace = 'OMA.R_' + target.rsplit('.', 1)[0].replace('.', '_')
    for key, expected in {
        'file': 'proofs/' + target + '.lean', 'type': 'step', 'problem': target,
        'target': namespace + '.H1', 'theorem': 'OMA.solution', 'errors': [],
        'ok': True, 'verdict': 'accepted', 'polarity': 'proof',
        'imports': 'OMAReductions.R_' + target.rsplit('.', 1)[0].replace('.', '_')
    }.items():
        check('verdict_' + key, verdict.get(key) == expected)
    reports = re.findall(r"^'OMA\.solution' depends on axioms: \[(.*?)\]$", verdict['log'], re.M)
    check('one_actual_allowed_axiom_report', reports == ['propext, Classical.choice, Quot.sound'])
    check('no_compiler_error_in_receipt', not re.search(r'(^|:)\d+:\d+: error', verdict['log']))
    check('no_forged_source_print_command', not re.search(r'^\s*#', source.decode(), re.M))
    check('native_run_and_job_succeeded', all(receipt[k]['status'] == 'completed' and
          receipt[k]['conclusion'] == 'success' for k in ('run', 'job')))
    check('all_workflow_steps_succeeded', all(s['status'] == 'completed' and
          s['conclusion'] == 'success' for s in receipt['job']['steps']))
    check('artifact_run_binding', receipt['artifact']['run_id'] == receipt['run']['id'] == 46374304483)
    check('artifact_source_binding', receipt['artifact']['head_sha'] == receipt['run']['head_sha'] ==
          receipt['source_head'] == 'f9f2ab872609a019488b01ba0354882f820b08af')
    files = receipt['runtime_diff']['files']
    check('runtime_diff_only_added_proof', len(files) == 1 and files[0]['filename'] == verdict['file'] and
          files[0]['status'] == 'added' and files[0]['deletions'] == 0)
    expected_blobs = {'check.sh': '0863c4994bab16c572c45e96c10ce850144e9a47',
                      'lint.py': '914bb07844255fbc60d56444be5cb9542ddf0823',
                      'check-proof.yml': '4fae001ee37ca1939c5f26e07aab927b2a77c91f'}
    for entry in receipt['checkers']:
        data = (ROOT / entry['name']).read_bytes()
        actual = sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        check('unchanged_' + entry['name'], actual == entry['git_blob'] == expected_blobs[entry['name']])
    check('main_merge_recorded', receipt['main_merge'] == '7ebd31f312e008e4ab3c633acc6b36d22688cd82' and
          receipt['merged_at'] is not None)
    check('guard_reconstruction_is_labelled', not receipt['runtime_compilation_unit_archived'] and
          receipt['expected_guard_reconstructed_from_frozen_checker'] ==
          'example : _root_.' + namespace + '.H1 := _root_.OMA.solution')
    print(json.dumps({'status': 'pass', 'checks_passed': len(checks), 'checks': checks,
                      'target': target, 'source_sha256': sha256(source).hexdigest(),
                      'actual_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
                      'full_runtime_unit_archived': False, 'whole_parent_claim': False}, indent=2))


if __name__ == '__main__':
    main()
