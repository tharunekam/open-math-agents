"""Audit actual foundation bytes and logs; no Lean or network operations."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parents[1] / 'continuation_math/canonical650k'
FOUND = ROOT / 'foundation'
HEAD = '395c43b6410b74470a4ffdd0af6e6be0d4bea779'
GRAPH = '5700f7ddafba74a0895f471af995737e117394046964de5cf41eae1591421ea0'
LEAVES = '69355af01c485109e3c77f9248648225d1c1793878b914e06625d48e3ff9ec11'
RUNNER = '4f2f5ffd2c5e8484a24abc4995d73500e5d0b23a32c8a746ac981a7f358b3a02'
FLAGS = ['lake', 'env', 'lean', '-j1', '-DElab.async=false', '-M10000']


def fp(data):
    if isinstance(data, Path):
        data = data.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def read(path):
    return json.loads(path.read_text())


def main():
    graph_bytes = (OLD / 'manifest.json').read_bytes()
    assert fp(graph_bytes)['sha256'] == GRAPH
    (ROOT / 'case-graph-manifest.json').write_bytes(graph_bytes)
    graph, proof = json.loads(graph_bytes), read(ROOT / 'proof-manifest.json')
    assert fp(ROOT / 'proof-manifest.json')['sha256'] == LEAVES
    assert fp(ROOT / 'run_canonical650k_leaves.py')['sha256'] == RUNNER
    integrity = read(FOUND / 'artifact-integrity.json')
    assert integrity['digest_verified'] and integrity['metadata']['workflow_run']['head_sha'] == HEAD
    assert integrity['metadata']['digest'] == 'sha256:82f66884df274945071303ee9711c29613f4f041fa9aa3ad6373dfc66df4b05c'
    files = integrity['files']
    receipt = read(FOUND / 'foundation.json')
    assert fp(FOUND / 'foundation.json') == files['foundation.json']
    assert receipt['provenance']['run_head'] == HEAD and receipt['provenance']['run_id'] == '46372047914'
    assert receipt['provenance']['runner_sha256'] == RUNNER
    assert receipt['provenance']['manifest_sha256'] == GRAPH
    assert receipt['provenance']['proof_manifest_sha256'] == LEAVES
    assert receipt['provenance']['auditor_sha256'] == '188f01ef6bb19ba659912509235b7eab0a3ccc06b0395a94acc628c520f8b4e4'
    assert receipt['provenance']['source_archive_sha256'] == 'b1e7eed652f004466925eb5ffc04b302e34becef3a9e5a8780c99979005d9f62'
    assert receipt['lint_sha256'] == '6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee'
    assert len(graph['reductions']) == len(receipt['reductions']) == 19
    expected_lint = {}
    rows = []
    for plan, entry in zip(graph['reductions'], receipt['reductions'], strict=True):
        name = plan['reduction'] + '.lean'
        source = (OLD / 'sources' / name).read_bytes()
        guard = (OLD / 'guards' / (name + '.txt')).read_bytes()
        assert fp(source) == {'bytes': plan['source_bytes'], 'sha256': plan['source_sha256']}
        assert fp(guard)['sha256'] == plan['guard_sha256']
        assert entry['source_sha256'] == plan['source_sha256']
        assert entry['guard_sha256'] == plan['guard_sha256']
        assert entry['augmented'] == fp(source + b'\n' + guard)
        assert entry['module'] == plan['result_module']
        module = entry['module'].split('.')[1]
        decl = 'OMA.' + module + '.main'
        log_name, time_name = 'logs/' + module + '.log', 'logs/' + module + '.time'
        stage = entry['stage']
        assert stage['exit_code'] == 0 and stage['timeout_seconds'] == 300
        assert stage['command'][4:10] == FLAGS
        assert stage['log'] == fp(FOUND / log_name) == files[log_name]
        assert stage['resources'] == fp(FOUND / time_name) == files[time_name]
        log = (FOUND / log_name).read_text()
        assert not re.search(r'(?im)\berror:|\bsorryAx\b|\buses [\'`]sorry[\'`]', log)
        reports = re.findall(r"^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\][ \t]*$", log, re.M)
        assert reports == [(decl, 'propext')]
        assert stage['axioms'] == ['propext'] and re.search(r'^' + re.escape(decl) + r'\s*:', log, re.M)
        metrics = (FOUND / time_name).read_text()
        assert re.search(r'(?m)^\s*Exit status: 0\s*$', metrics)
        rss = int(re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)', metrics)[1])
        assert entry['objects'] and all(files['objects/' + n] == v for n, v in entry['objects'].items())
        expected_lint['reductions/' + name] = (plan['parent_proposition'], decl, plan['import_module'])
        rows.append({'module': entry['module'], 'source_sha256': plan['source_sha256'],
                     'guard_sha256': plan['guard_sha256'], 'augmented': entry['augmented'],
                     'elapsed_seconds': stage['elapsed_seconds'], 'maximum_rss_kib': rss,
                     'objects_independently_hashed_in_archive': entry['objects']})
    old_leaves = {r['heap']: r for r in graph['terminals']}
    assert len(proof['proofs']) == 56
    for row in proof['proofs']:
        previous = old_leaves[row['heap']]
        assert all(previous[k] == row[k] for k in ['path', 'target', 'parent_import', 'conditional_statement_sha256', 'native_actions'])
        assert 0 < row['source_bytes'] <= 512 * 1024
        expected_lint[row['path']] = (row['target'], 'OMA.solution', row['parent_import'])
    assert set(receipt['lint']) == set(expected_lint) and len(expected_lint) == 75
    for path, expected in expected_lint.items():
        item = FOUND / 'lint' / (Path(path).name + '.json')
        log = read(item)
        assert fp(item) == receipt['lint'][path] == files['lint/' + item.name]
        assert log['ok'] is True and log['file'] == path
        assert (log['target'], log['theorem'], log['imports']) == expected
    batches, weights = [[] for _ in range(16)], [0] * 16
    for row in sorted(proof['proofs'], key=lambda x: (-x['native_actions'], x['heap'])):
        i = min(range(16), key=lambda i: (weights[i], i))
        batches[i].append(row['heap']); weights[i] += row['native_actions']
    assert receipt['batches'] == batches
    assert len({x for b in batches for x in b}) == sum(map(len, batches)) == 56
    excerpt = (FOUND / 'runtime-and-source-checks.log').read_text()
    assert 'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in excerpt
    assert 'canonical650k-sources.tar.gz: OK' in excerpt and 'run_canonical650k_leaves.py: OK' in excerpt
    result = {'schema': 'independent-submitted56-foundation-review-v1', 'run_id': 46372047914,
              'head': HEAD, 'artifact_id': 15355400824, 'artifact_sha256': integrity['metadata']['digest'][7:],
              'foundation_receipt': fp(FOUND / 'foundation.json'), 'foundation_passed': True,
              'reduction_sources_and_guards_independently_bound': 19,
              'actual_reduction_compiles_passed': 19, 'actual_axioms_each': ['propext'],
              'actual_stock_lint_receipts_verified': 75, 'terminal_manifest_entries_bound': 56,
              'terminal_source_bytes_sum': sum(r['source_bytes'] for r in proof['proofs']),
              'maximum_terminal_source_bytes': max(r['source_bytes'] for r in proof['proofs']),
              'runner_authenticated_source_archive_sha256': receipt['provenance']['source_archive_sha256'],
              'source_archive_independently_retrieved': False,
              'source_archive_reader_limit': 'The 1,444,898-byte binary is empty via Contents API fetch_file including base64; UTF-8 fetch_blob and generic git/blobs reject binary.',
              'terminal_kernel_verdicts_from_this_foundation': 0,
              'official_acceptance_from_this_foundation': False, 'batches': batches,
              'reductions': rows}
    (FOUND / 'independent_audit.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k not in {'reductions', 'batches'}}, indent=2))


if __name__ == '__main__':
    main()
