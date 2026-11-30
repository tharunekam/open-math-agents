"""Replay the downloaded receipt's bindings; this does not run the Lean compiler."""
from pathlib import Path
from hashlib import sha256, sha1
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent


def digest(name):
    return sha256((ROOT / name).read_bytes()).hexdigest()


def main():
    checks = []

    def check(name, condition):
        assert condition, name
        checks.append(name)

    record = json.loads((ROOT / 'RUN_BINDINGS.json').read_text())
    raw = (ROOT / 'original-artifact.zip').read_bytes()
    check('original_zip_matches_github_digest',
          'sha256:' + sha256(raw).hexdigest() == record['artifact']['digest'])
    check('original_zip_size', len(raw) == record['artifact']['size_in_bytes'] == 524)
    with zipfile.ZipFile(ROOT / 'original-artifact.zip') as archive:
        check('exact_artifact_members', sorted(archive.namelist()) == ['pr.txt', 'verdict.json'])
        for name in archive.namelist():
            check('extracted_' + name, archive.read(name) == (ROOT / name).read_bytes())
    verdict = json.loads((ROOT / 'verdict.json').read_text())
    check('artifact_pr_number', (ROOT / 'pr.txt').read_text().strip() == '33')
    for key, value in {
        'file': 'proofs/oeis-a303543.R1.H1.lean', 'type': 'step',
        'problem': 'oeis-a303543.R1.H1', 'ok': True, 'polarity': 'proof',
        'theorem': 'OMA.solution', 'imports': 'OMAReductions.R_oeis_a303543_R1',
        'errors': [], 'target': 'OMA.R_oeis_a303543_R1.H1',
        'prerequisite': 'reductions/oeis-a303543.R1.lean', 'verdict': 'accepted'
    }.items():
        check('verdict_' + key, verdict.get(key) == value)
    check('actual_single_axiom_report', verdict['log'].strip() ==
          "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]")
    proof = (ROOT / 'proof_snapshot.lean').read_bytes()
    check('proof_sha256', sha256(proof).hexdigest() == record['proof_sha256'] ==
          'd7ba19286c061a51e5ef22f2a5d39023e72de7ec9dd1810bfadb2e23435dead5')
    blob = sha1(b'blob ' + str(len(proof)).encode() + b'\0' + proof).hexdigest()
    check('same_source_blob_at_head_and_runtime_merge', blob == record['proof_git_blob'] ==
          record['merge_proof_git_blob'] == '8cc64ba264829e65469624e8b5dd7094ba849a9f')
    head = 'bc6e24c9da95c40cd1653fab57a2726c878b015e'
    check('run_and_artifact_identify_same_head',
          record['head_sha'] == record['run']['head_sha'] == record['artifact']['head_sha'] == head)
    check('run_and_artifact_identify_same_run', record['run']['id'] ==
          record['artifact']['run_id'] == 46373856024)
    check('run_success', record['run']['status'] == 'completed' and record['run']['conclusion'] == 'success')
    check('job_success', record['job']['id'] == 141696689312 and
          record['job']['status'] == 'completed' and record['job']['conclusion'] == 'success')
    check('all_recorded_steps_succeeded', all(s['status'] == 'completed' and
          s['conclusion'] == 'success' for s in record['job']['steps']))
    diff = record['comparison']['files']
    check('runtime_merge_changes_only_exact_proof', len(diff) == 1 and
          diff[0]['filename'] == record['proof_path'] and diff[0]['status'] == 'added' and diff[0]['deletions'] == 0)
    for name, expected in {
        'check.sh': '566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6',
        'lint.py': '6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee',
        'check-proof.yml': 'd54aad9353af153e01b1475f1ddc67f78912a7be6299bf2464f7ce9883fb511b'
    }.items():
        check('frozen_' + name, digest(name) == expected)
    checker = (ROOT / 'check.sh').read_text()
    check('checker_appends_root_qualified_guard',
          'print("example : %s := _root_.%s" % (root, th))' in checker and
          'printf' in checker and '#print axioms %s' in checker)
    check('proof_contains_no_forged_print_command', not re.search(r'^\s*#', proof.decode(), re.M))
    excerpts = (ROOT / 'job-binding-excerpts.log').read_text()
    check('runtime_merge_logged', 'HEAD is now at e9a87cd6 Merge ' + head +
          ' into 9b070864d45f608dd5f3a25c4c9df7e217fbebbe' in excerpts)
    check('formal_conjectures_pin_logged', 'lean-mnt-v1-' + record['formal_conjectures_pin_from_job_log'] in excerpts)
    check('acceptance_logged', 'accepted - kernel accepted; axioms within propext, Classical.choice, Quot.sound' in excerpts)
    print(json.dumps({
        'status': 'pass', 'checks_passed': len(checks), 'checks': checks,
        'target': record['target'], 'source_sha256': sha256(proof).hexdigest(),
        'actual_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'expected_guard_reconstructed_from_frozen_checker':
            'example : _root_.OMA.R_oeis_a303543_R1.H1 := _root_.OMA.solution',
        'evidence_limits': record['evidence_limits']
    }, indent=2))


if __name__ == '__main__':
    main()
