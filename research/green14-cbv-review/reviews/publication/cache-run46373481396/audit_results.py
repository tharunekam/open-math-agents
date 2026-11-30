"""Independent read-only audit of the authenticated small cache-pair artifact."""
from pathlib import Path
from hashlib import sha256
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE / 'cache-probe-result'
EXPECTED_HEAD = '29295efc39dfda3a54f5508f48629fef2c1f7b51'
RUNNER = 'd8718507915d8a78bf1bf23aae9856fce532f22105b845336587f965e1430f7e'
SOURCES = {
    'baseline': ('Green14CacheBaseline', 396786, 'ff1796c3c4273fa48230e58eb1d1ba0039312c0cc7c958230279a79e4f107eeb'),
    'cached': ('Green14CacheCandidate', 397037, 'ae307385b47337acea927f9a03cee9f0576cbc2707ca4940edae6c57ca314fef'),
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
PUBLIC = {'OMA.green15_diagnostic', 'OMA.Green14CacheReview.conditionalRegisteredTargetGuard',
          'OMA.W315Gap112.cachedFiniteSubtree82Guard'}
PATTERN = re.compile(r"^'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$", re.M)


def fp(path):
    b = path.read_bytes()
    return {'bytes': len(b), 'sha256': sha256(b).hexdigest()}


def load(name):
    return json.loads((ROOT / name).read_text())


def main():
    provenance = load('provenance.json')
    assert provenance['head_commit'] == EXPECTED_HEAD
    assert provenance['run_id'] == '46373481396'
    assert provenance['runner']['sha256'] == RUNNER
    runtime = provenance['runtime']
    assert runtime['formal_conjectures_commit'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    assert runtime['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474'
    assert runtime['lean_commit'] == '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
    assert provenance['full_target_proved'] is False and provenance['official_acceptance'] is False
    results = {}
    for variant, (module, length, digest) in SOURCES.items():
        source = fp(ROOT / (module + '.lean'))
        assert source == {'bytes': length, 'sha256': digest}
        recorded = load(variant + '-result.json')
        assert recorded['source'] == source
        assert recorded['module'] == module and recorded['variant'] == variant
        assert recorded['log'] == fp(ROOT / (variant + '.log'))
        assert recorded['resources'] == fp(ROOT / (variant + '-resources.log'))
        log = (ROOT / (variant + '.log')).read_text(errors='replace')
        matches = PATTERN.findall(log)
        names = [name for name, body in matches]
        starts = re.findall(r"^'[^'\r\n]+' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
        reports = {name: [a.strip() for a in body.split(',') if a.strip()] for name, body in matches}
        private = [name for name in names if re.fullmatch(r'_private\.' + re.escape(module) + r'\.\d+\.OMA\.W315Gap112\.timedSubtree82', name)]
        report_check = len(matches) == 4 and len(starts) == 4 and len(set(names)) == 4 and len(private) == 1
        report_check = report_check and set(names) == PUBLIC | set(private)
        allowed = all(set(axioms) <= ALLOWED for axioms in reports.values())
        errors = [line for line in log.splitlines() if re.search(r'\berror:', line)]
        source_pass = recorded['compiler_returncode'] == 0 and recorded['timed_out'] is False
        passed = source_pass and report_check and allowed and not errors and 'sorryAx' not in log
        assert recorded['passed'] == passed
        assert recorded['axiom_reports'] == reports
        assert recorded['full_target_proved'] is False and recorded['official_acceptance'] is False
        assert recorded['limits'] == {'timeout_seconds': 300, 'termination_grace_seconds': 10,
                                      'lean_memory_option_mb': 10000, 'address_space_cap': None}
        command = recorded['command']
        assert command[:2] == ['/usr/bin/time', '-v']
        assert command[-9:-4] == ['lake', 'env', 'lean', '-j1', '-DElab.async=false']
        assert command[-4] == '-M10000' and command[-3] == '-o' and command[-1] == module + '.lean'
        resources = (ROOT / (variant + '-resources.log')).read_text()
        rss = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)', resources)
        assert (int(rss[1]) if rss else None) == recorded['maximum_rss_kib']
        elapsed = re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*([\d:.]+)', resources)
        obj = recorded['object']
        if passed:
            assert obj and obj['bytes'] > 0 and re.fullmatch(r'[0-9a-f]{64}', obj['sha256'])
            assert re.search(r'Exit status:\s*0\s*$', resources)
        results[variant] = {'passed': passed, 'compiler_exit': recorded['compiler_returncode'],
                            'timed_out': recorded['timed_out'], 'source': source,
                            'reports': reports, 'errors': errors,
                            'elapsed_seconds': recorded['elapsed_seconds'],
                            'gnu_time_elapsed': elapsed[1] if elapsed else None,
                            'maximum_rss_kib': recorded['maximum_rss_kib'],
                            'object_reported_by_pinned_runner': obj,
                            'object_independently_rehashed_from_archive': False}
    summary = load('summary.json')
    assert summary['provenance_sha256'] == fp(ROOT / 'provenance.json')['sha256']
    assert summary['variants'] == {v: load(v + '-result.json') for v in SOURCES}
    assert summary['passed'] == all(x['passed'] for x in results.values())
    assert summary['full_target_proved'] is False and summary['official_acceptance'] is False
    final = {'schema': 'green14-cache-actual-evidence-audit-v1', 'run': 46373481396,
             'head': EXPECTED_HEAD, 'artifact_integrity': json.loads((HERE / 'artifact-integrity.json').read_text()),
             'evidence_consistent': True, 'pair_passed': summary['passed'], 'variants': results,
             'comparison': summary['comparison'], 'full_target_proved': False, 'official_acceptance': False}
    (HERE / 'independent_audit.json').write_text(json.dumps(final, indent=2) + '\n')
    print(json.dumps(final, indent=2))


if __name__ == '__main__':
    main()
