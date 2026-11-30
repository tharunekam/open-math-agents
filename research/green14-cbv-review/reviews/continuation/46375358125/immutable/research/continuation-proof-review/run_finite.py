"""Run the current unchanged official checker on one frozen complementary candidate."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import time


def fingerprint(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def insist(condition, reason):
    if not condition:
        raise ValueError(reason)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--fc', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--id', required=True)
    args = parser.parse_args()
    repo, fc, out = args.repo.resolve(), args.fc.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    root = repo / 'research/continuation-proof-review'
    manifest = json.loads((root / 'finite/inputs.json').read_text())
    insist(args.id in manifest['proofs'], 'unknown frozen candidate')
    expected = manifest['proofs'][args.id]
    source = root / 'finite' / (args.id + '.lean')
    proof = repo / expected['file']
    receipt = {'format': 'complementary-official-check-result-v1', 'problem': args.id,
               'run_id': os.environ['GITHUB_RUN_ID'], 'run_head': os.environ['GITHUB_SHA'],
               'proof': fingerprint(source), 'manifest': fingerprint(root / 'finite/inputs.json'),
               'runner': fingerprint(Path(__file__)), 'checker_accepted': False,
               'normal_pr_acceptance': False, 'parent_conjecture_proved': False,
               'target_claim_or_lease_created': False, 'source_mutated': False}
    try:
        insist(fingerprint(source) == expected['proof'], 'candidate byte identity')
        for path, key in [('tools/check.sh', 'checker_blob'), ('tools/lint.py', 'linter_blob')]:
            insist(fingerprint(repo / path)['git_blob'] == manifest[key], 'unchanged ' + path)
        for kind in ['reduction', 'statement']:
            insist(fingerprint(repo / expected[kind + '_path']) == expected[kind],
                   'exact ' + kind + ' source')
        catalog = json.loads((repo / 'data/catalog.json').read_text())
        insist(catalog['meta']['upstreamCommit'] == manifest['formal_conjectures_commit'], 'catalog pin')
        for project, pin in [(fc, manifest['formal_conjectures_commit']),
                             (fc / '.lake/packages/mathlib', manifest['mathlib_commit'])]:
            actual = subprocess.check_output(['git', '-C', str(project), 'rev-parse', 'HEAD'], text=True).strip()
            insist(actual == pin, 'dependency pin: ' + str(project))
        version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=fc, text=True)
        insist('version 4.33.1,' in version and
               'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version, 'compiler pin')
        (out / 'lean-version.txt').write_text(version)
        insist(not proof.exists() and not proof.is_symlink(), 'candidate output must be new')
        proof.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, proof)
        shutil.copyfile(source, out / (args.id + '.lean'))
        receipt['inputs_verified'] = True
        command = ['bash', 'tools/check.sh', expected['file'], str(out / 'verdict.json')]
        start = time.monotonic()
        with (out / 'checker.log').open('w') as log:
            run = subprocess.run(command, cwd=repo, stdout=log, stderr=subprocess.STDOUT, timeout=3300)
        receipt.update(command=command, exit_code=run.returncode,
                       elapsed_seconds=round(time.monotonic() - start, 3),
                       checker_log=fingerprint(out / 'checker.log'))
        insist(fingerprint(proof) == expected['proof'], 'checker input remains exact')
        verdict = json.loads((out / 'verdict.json').read_text())
        receipt['verdict'] = fingerprint(out / 'verdict.json')
        receipt['actual_verdict'] = verdict
        insist(run.returncode == 0 and verdict.get('verdict') == 'accepted', 'official checker did not accept')
        insist(verdict.get('file') == expected['file'] and verdict.get('target') == expected['target']
               and verdict.get('problem') == args.id and verdict.get('theorem') == 'OMA.solution'
               and verdict.get('imports') == expected['import'] and verdict.get('errors') == [],
               'official verdict exact target')
        text = verdict.get('log', '')
        reports = re.findall(r"'OMA\.solution' depends on axioms: \[([^]]*)\]", text)
        empty = re.findall(r"'OMA\.solution' does not depend on any axioms", text)
        insist(len(reports) + len(empty) == 1, 'complete actual named axiom report')
        axioms = {v.strip() for v in reports[0].split(',') if v.strip()} if reports else set()
        insist(axioms <= {'propext', 'Classical.choice', 'Quot.sound'} and 'sorryAx' not in text,
               'only allowed axioms')
        receipt['axioms'] = sorted(axioms)
        receipt['checker_accepted'] = True
    except Exception as exc:
        receipt['error'] = str(exc)
        raise
    finally:
        (out / 'result.json').write_text(json.dumps(receipt, indent=2) + '\n')
        print(json.dumps(receipt, indent=2), flush=True)


if __name__ == '__main__':
    main()
