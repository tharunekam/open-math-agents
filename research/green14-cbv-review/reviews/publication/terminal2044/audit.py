"""Audit retained real terminal2044 evidence; this does not invoke Lean.

The parent downloaded and hashed the complete 2,337,963-byte artifact in memory.
artifact_inventory.json records actual object fingerprints; no objects are retained.
"""
from pathlib import Path
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
ART = BASE / 'terminal2044-result'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
COLORS = [(74, False), (77, False), (80, False), (83, False), (86, False),
          (89, False), (92, False), (95, False), (98, True), (53, False)]


def check(ok, why):
    if not ok:
        raise ValueError(why)


def fp(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def git(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def compact(text):
    return re.sub(r'\s+', '', text)


def main():
    public = json.loads((BASE / 'public_evidence.json').read_text())
    inv = json.loads((BASE / 'artifact_inventory.json').read_text())
    receipt = json.loads((ART / 'result.json').read_text())
    check(inv['archive_bytes'] == public['artifact']['size_in_bytes'] == 2337963,
          'archive length')
    check('sha256:' + inv['archive_sha256'] == public['artifact']['digest'] ==
          'sha256:2f3486a1782aa64027e19d42f810ab640bff6ca05322c87504141b6c6913a59a',
          'actual archive digest')
    rows = {r['path']: {'bytes': r['bytes'], 'sha256': r['sha256']} for r in inv['members']}
    check(len(rows) == len(inv['members']) == 20, 'exact artifact inventory')
    for name, expected in rows.items():
        path = BASE / name
        if path.suffix != '.olean':
            check(fp(path.read_bytes()) == expected, 'retained member: ' + name)
    check(receipt['run_head'] == public['head_sha'] ==
          '21c01e9027aa6ebdf444248abd64c84fe4f486a4', 'source head')
    check(receipt['run_id'] == '46366940666', 'run id')
    check(receipt['kernel_verified_conditional_terminal'] is True and
          receipt['registered_full_h1_verified'] is False and
          receipt['official_acceptance'] is False, 'honest receipt scope')
    check(receipt['color_premises'] == [list(x) for x in COLORS], 'exact ten colors')
    check(receipt['formal_conjectures_commit'] ==
          '9097e2f90e66d2f6244209cb1c07f7120d17ec53' and
          receipt['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474', 'pins')
    runner = (BASE / 'runner.py').read_bytes()
    check(fp(runner) == receipt['runner'] and git(runner) == public['runner_git_blob'],
          'actual runner source')
    reduction = (BASE / 'registered_reduction.lean').read_bytes()
    check(git(reduction) == public['reduction_git_blob'] == receipt['reduction_blob'],
          'registered reduction source')
    check(git((BASE / 'workflow.yml').read_bytes()) == public['workflow_git_blob'],
          'workflow source')
    results = []
    check([m['role'] for m in receipt['modules']] == ['control', 'terminal'], 'roles')
    for m in receipt['modules']:
        role, stem = m['role'], m['module']
        folder = ART / role
        source = (folder / 'original.lean').read_bytes()
        guard = (folder / 'guard.txt').read_bytes()
        checked = (folder / (stem + '.lean')).read_bytes()
        imported = (folder / (stem + 'Guard.lean')).read_bytes()
        for key, data in [('source', source), ('guard', guard),
                          ('augmented_source', checked), ('import_guard', imported)]:
            check(fp(data) == m[key], role + ' ' + key)
        check(checked == source + b'\n' + guard, 'exact augmented source')
        check(imported == ('import ' + stem + '\n\n').encode() + guard, 'fresh import')
        check(m['kernel_verified'] is True, role + ' kernel status')
        for obj, val in m['objects'].items():
            check(rows['terminal2044-result/' + role + '/' + obj] == val,
                  'actual object digest ' + obj)
        stage_results = []
        check([s['stage'] for s in m['stages']] == ['source', 'import-guard'], 'stages')
        for stage in m['stages']:
            name = stage['stage']
            log = (folder / (name + '.log')).read_bytes()
            resources = (folder / (name + '.time')).read_bytes()
            check(fp(log) == stage['log'] and fp(resources) == stage['resources'],
                  role + ' actual log digests')
            text, resource_text = log.decode(), resources.decode()
            reports = re.findall(r"'OMA\.solution' depends on axioms: \[([^]]*)\]", text)
            check(len(reports) == 1, 'one complete named axiom report')
            axioms = {a.strip() for a in reports[0].split(',')}
            check(axioms == ALLOWED == set(stage['axioms']), 'actual allowed axioms')
            check(not re.search(r'\bsorryAx\b|\berror:', text), 'clean actual compiler log')
            check(stage['exit_code'] == 0 and stage['verified'] is True and
                  re.search(r'Exit status:\s*0\s*$', resource_text), 'actual exit zero')
            check(stage['elapsed_seconds'] < stage['timeout_seconds'], 'within timeout')
            check('-j1' in stage['command'] and '-DElab.async=false' in stage['command']
                  and '-M10000' in stage['command'], 'recorded flags')
            rss = int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',
                                resource_text).group(1))
            stage_results.append({'stage': name, 'exit_code': 0,
                                  'seconds': stage['elapsed_seconds'], 'rss_kib': rss,
                                  'allowed_axioms': sorted(axioms)})
        results.append({'role': role, 'source': fp(source), 'stages': stage_results})
    source = (ART / 'terminal/original.lean').read_bytes()
    guard = (ART / 'terminal/guard.txt').read_bytes()
    check(git(source) == public['source_git_blob'] ==
          '52b6955083b3208f1d5b1e981fed757a8a868ef4', 'compiled exact Git source')
    check(git(guard) == public['guard_git_blob'], 'compiled exact Git guard')
    source_text, guard_text = source.decode(), guard.decode()
    target = source_text.rsplit('theorem OMA.solution :', 1)[1].split(':=', 1)[0]
    guard_target = guard_text.split('#check (_root_.OMA.solution :', 1)[1].split(
        ')\n#print axioms _root_.OMA.solution', 1)[0]
    check(compact(target) == compact(guard_target), 'literal source and root guard target')
    for p, color in COLORS:
        literal = f'r (Fin.ofNat 217 {p}) = {str(color).lower()} →'
        check(target.count(literal) == 1, 'one expected literal: ' + literal)
        target = target.replace(literal, '', 1)
    registered = reduction.decode().split('def H1 : Prop :=', 1)[1].split('def H2', 1)[0]
    check(compact(target) == compact(registered), 'remove only colors gives exact H1')
    check('Evidence' not in guard_text and 'RemainingCuts' not in guard_text,
          'no computational proof assumptions')
    import_lines = re.findall(r'^import .*$', source_text, re.M)
    check(import_lines == ['import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1',
                           'import Mathlib'], 'self-contained permitted imports')
    check(len(source) < 512 * 1024, 'ordinary file-size limit')
    check(len(re.findall(r'check_sound 218 s\d+ \d+ \(by decide \+kernel\)', source_text)) == 383,
          '383 explicit kernel-computation closures')
    report = {
        'verdict': 'pass', 'reviewer': '/root',
        'scope': 'One exact conditional Green14 terminal; ten literal color premises remain.',
        'run_id': public['run_id'], 'head_sha': public['head_sha'],
        'artifact_id': inv['artifact_id'], 'artifact_sha256': inv['archive_sha256'],
        'compiled_source_git_blob': git(source), 'source_bytes': len(source),
        'literal_target_matches_registered_H1_after_removing_only_ten_colors': True,
        'computational_closure_assumptions': 0, 'kernel_checked_closures': 383,
        'kernel_verified_conditional_terminal': True, 'official_acceptance': False,
        'whole_H1_coverage_from_this_run': False,
        'stages': results,
        'limits': ['The other terminal cases and canonical registration require their own checks.',
                   'This audit checks existing actual compiler evidence; it does not rerun Lean.',
                   'Objects were hashed from the original ZIP in memory and discarded.'],
    }
    (BASE / 'INDEPENDENT_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
