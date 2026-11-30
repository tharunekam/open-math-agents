"""Freeze actual 56-leaf evidence and separately audited normal PR acceptance."""
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
HEAD = '395c43b6410b74470a4ffdd0af6e6be0d4bea779'
RUN = 46372047914
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
REPORT = re.compile(r"^'([^'\r\n]+)' depends on axioms:\s*\[([^\]]*)\][ \t]*$", re.M)


def read(path):
    return json.loads(path.read_text())


def fp(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': sha256(data).hexdigest()}


def write(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def main():
    foundation = read(ROOT / 'foundation/foundation.json')
    foundation_audit = read(ROOT / 'foundation/independent_audit.json')
    progress = read(ROOT / 'PROGRESS.json')
    plans = {r['heap']: r for r in read(ROOT / 'proof-manifest.json')['proofs']}
    graph = read(ROOT / 'case-graph-manifest.json')
    graph_leaves = {r['heap']: r for r in graph['terminals']}
    assert progress['independently_audited_completed_leaves'] == 56
    assert progress['remaining_heaps'] == [] and len(progress['batches']) == 16
    assert all(r['passed'] for r in progress['batches'])
    assert foundation['provenance']['run_head'] == HEAD
    assert foundation['provenance']['run_id'] == str(RUN)

    collection = read(ROOT / 'collection/result.json')
    collection_id = read(ROOT / 'collection/artifact-integrity.json')
    assert collection_id['digest_verified'] is True
    assert collection_id['metadata']['workflow_run']['id'] == RUN
    assert collection_id['metadata']['workflow_run']['head_sha'] == HEAD
    assert fp(ROOT / 'collection/result.json') == collection_id['files']['result.json']
    assert collection['schema'] == 'canonical650k-leaf-collection-v1'
    assert collection['provenance'] == foundation['provenance']
    assert collection['foundation_sha256'] == fp(ROOT / 'foundation/foundation.json')['sha256']
    assert collection['kernel_verified_all_56_candidate_leaves'] is True
    assert collection['terminal_count'] == 56
    assert collection['composed_parent_checked_by_this_run'] is False
    assert collection['official_acceptance'] is False
    assert collection['registered_new_reductions'] == 0

    source_readbacks = read(ROOT / 'publication-sources/independent_source_readback.json')
    source_by_heap = {v['heap']: {**v, 'pr': v['number']} for v in source_readbacks}
    pr38 = read(ROOT / 'pr38/independent_audit.json')
    source_by_heap[3] = {'pr': 38, 'head': pr38['head'],
                         'git_blob': pr38['source']['git_blob'],
                         'local_source': 'pr38/proof.lean'}
    tested = {v['heap']: v for v in read(ROOT / 'publication-sources/tested-merge-readbacks.json')}
    merged = {v['heap']: v for v in read(ROOT / 'publication-sources/merged-readbacks.json')}
    official = []
    for folder in sorted((ROOT / 'publication-sources').glob('pr*')):
        directory = folder / 'official'
        if not directory.is_dir():
            continue
        api = read(directory / 'api-snapshot.json')
        heap, pr = api['heap'], api['pr']
        verdict = read(directory / 'verdict.json')
        identity = read(directory / 'artifact-integrity.json')
        assert identity['digest_verified'] is True
        assert (directory / 'pr.txt').read_text().strip() == str(pr)
        assert fp(directory / 'verdict.json') == identity['files']['verdict.json']
        assert api['job']['conclusion'] == api['workflow_run']['conclusion'] == 'success'
        assert api['job']['status'] == api['workflow_run']['status'] == 'completed'
        assert identity['metadata']['workflow_run']['id'] == api['workflow_run']['id']
        assert identity['metadata']['workflow_run']['head_sha'] == api['head']
        row = plans[heap]
        assert verdict['file'] == row['path'] and verdict['target'] == row['target']
        assert verdict['imports'] == row['parent_import'] and verdict['theorem'] == 'OMA.solution'
        assert verdict['ok'] is True and verdict['errors'] == [] and verdict['verdict'] == 'accepted'
        assert verdict['polarity'] == 'proof'
        reports = REPORT.findall(verdict['log'])
        assert len(reports) == 1 and reports[0][0] == 'OMA.solution'
        axioms = [v.strip() for v in reports[0][1].split(',') if v.strip()]
        assert len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED
        assert not re.search(r'\bsorryAx\b|^.*\berror:', verdict['log'], re.M)
        actual_log = (directory / 'job.log').read_text()
        merge = tested[heap]
        checkout = re.findall(r'git log -1 --format=%H\n[^\r\n ]+ ([0-9a-f]{40})', actual_log)
        assert checkout == [merge['tested_merge']]
        assert 'Merge ' + api['head'] + ' into ' in actual_log
        assert merge['head'] == api['head'] == source_by_heap[heap]['head']
        assert merge['files']['proof']['git_blob'] == source_by_heap[heap]['git_blob']
        assert merge['files']['checker']['git_blob'] == '0863c4994bab16c572c45e96c10ce850144e9a47'
        assert merge['files']['linter']['git_blob'] == '914bb07844255fbc60d56444be5cb9542ddf0823'
        expected_parent = '81c845f03092c90d10b06cdad5242270007962c3' if heap in [9, 21, 45, 46] else 'fcdc91d99b550c2f74916a82b855f233af684d06'
        assert merge['files']['parent']['git_blob'] == expected_parent
        evidence = {'heap': heap, 'pr': pr, 'head': api['head'], 'target': row['target'],
                    'source': {'path': row['path'], 'bytes': row['source_bytes'],
                               'sha256': row['source_sha256'], 'git_blob': source_by_heap[heap]['git_blob']},
                    'tested_merge': merge['tested_merge'], 'tested_files': merge['files'],
                    'run_id': api['workflow_run']['id'], 'job_id': api['job']['id'],
                    'artifact_id': identity['metadata']['id'],
                    'artifact_sha256': identity['metadata']['digest'][7:],
                    'verdict_file': fp(directory / 'verdict.json'), 'job_log': fp(directory / 'job.log'),
                    'actual_axiom_report': "'OMA.solution' depends on axioms: [" + reports[0][1] + ']',
                    'axioms': sorted(axioms), 'official_acceptance': True,
                    'publication_merge_audited_in_this_packet': heap in merged,
                    'checker_and_linter_unchanged': True}
        if heap in merged:
            assert merged[heap]['head'] == api['head']
            assert merged[heap]['git_blob'] == source_by_heap[heap]['git_blob']
            assert merged[heap]['accepted_source_unchanged'] is True
            assert merged[heap]['merged'] is True and merged[heap]['merged_by_this_reviewer'] is False
            evidence['merge_readback'] = merged[heap]
        write(folder / 'independent_audit.json', evidence)
        official.append(evidence)

    entries, batches = [], []
    for index in range(16):
        folder = ROOT / f'batches/batch-{index:02d}'
        receipt, audit = read(folder / 'receipt.json'), read(folder / 'independent_audit.json')
        identity = read(folder / 'artifact-integrity.json')
        assert audit['complete_batch_passed'] is True and receipt['kernel_verified_batch'] is True
        assert fp(folder / 'independent_audit.json')['sha256'] == progress['batches'][index]['audit_sha256']
        assert fp(folder / 'receipt.json')['sha256'] == collection['batch_receipt_sha256'][index]
        assert audit['receipt'] == fp(folder / 'receipt.json')
        assert receipt['provenance'] == collection['provenance']
        assert [v['heap'] for v in audit['entries']] == receipt['heaps'] == foundation['batches'][index]
        batches.append({'batch': index, 'artifact_id': identity['metadata']['id'],
                        'artifact_sha256': identity['metadata']['digest'][7:],
                        'receipt': fp(folder / 'receipt.json'), 'heaps': receipt['heaps'],
                        'independent_audit': fp(folder / 'independent_audit.json')})
        for raw, checked in zip(receipt['entries'], audit['entries'], strict=True):
            heap = raw['heap']; row = plans[heap]
            assert raw['heap'] == checked['heap']
            assert checked['literal_statement_and_color_prefix_independently_verified'] is True
            own_source = source_by_heap.get(heap)
            if own_source:
                data = (ROOT / own_source['local_source']).read_bytes()
                assert {'bytes': len(data), 'sha256': sha256(data).hexdigest()} == raw['source']
                guard = (folder / f'leaf-{heap}/Canonical650kLeaf{heap}Guard.lean').read_bytes().split(b'\n\n', 1)[1]
                augmented = data + b'\n' + guard
                assert {'bytes': len(augmented), 'sha256': sha256(augmented).hexdigest()} == raw['augmented_source']
            phases = {}
            for label, key in [('source', 'source_check'), ('fresh_import', 'import_check')]:
                actual = raw[key]
                checked_phase = checked['source_check' if label == 'source' else 'fresh_import_check']
                assert actual['exit_code'] == checked_phase['exit_code'] == 0
                name = 'source' if label == 'source' else 'import'
                logpath = folder / f'leaf-{heap}/{name}.log'
                text = logpath.read_text()
                assert fp(logpath) == actual['log']
                reports = REPORT.findall(text)
                assert len(reports) == 1 and reports[0][0] == 'OMA.solution'
                phases[label] = {**actual, 'maximum_rss_kib': checked_phase['maximum_rss_kib'],
                                  'exact_named_and_literal_type_checks_passed': True,
                                  'actual_axiom_report': "'OMA.solution' depends on axioms: [" + reports[0][1] + ']'}
            entries.append({'heap': heap, 'batch': index, 'target': row['target'], 'path': row['path'],
                            'parent_import': row['parent_import'], 'color_premises': graph_leaves[heap]['assumptions'],
                            'literal_statement_sha256': row['conditional_statement_sha256'],
                            'original_source': raw['source'], 'guard_suffix': raw['guard'],
                            'augmented_source': raw['augmented_source'], 'fresh_import_source': raw['import_source'],
                            'original_and_augmented_source_independently_rehashed': own_source is not None,
                            'independent_source_reference': ({'pr': own_source['pr'], 'head': own_source['head'],
                                                               'git_blob': own_source['git_blob']} if own_source else None),
                            'source_digest_enforced_by_pinned_executed_runner': True,
                            'objects_independently_hashed_from_artifact': raw['objects'],
                            'stages': phases, 'official_acceptance_from_matrix': False})

    entries.sort(key=lambda value: value['heap'])
    assert [v['heap'] for v in entries] == sorted(plans)
    assert len(entries) == len({v['heap'] for v in entries}) == 56
    expected_collected = []
    for row in entries:
        expected_collected.append({'heap': row['heap'], 'target': row['target'],
                                   'source': row['original_source'], 'guard': row['guard_suffix'],
                                   'source_seconds': row['stages']['source']['elapsed_seconds'],
                                   'import_seconds': row['stages']['fresh_import']['elapsed_seconds'],
                                   'axioms': row['stages']['fresh_import']['axioms']})
    assert collection['leaves'] == expected_collected
    final = {'schema': 'independent-submitted56-final-evidence-v1', 'run_id': RUN, 'head': HEAD,
             'run_url': f'https://github.com/tharunekam/open-math-agents/actions/runs/{RUN}',
             'all_56_leaf_source_and_fresh_import_checks_audited': True,
             'all_16_batch_archives_independently_authenticated': True,
             'final_collection_independently_cross_checked': True,
             'composed_parent_checked_by_this_run': False, 'official_acceptance_from_matrix': False,
             'registered_full_gap112_H1_closure_claimed': False,
             'provenance': collection['provenance'],
             'source_inputs': {'workflow': fp(ROOT / 'workflow.yml'),
                               'runner': fp(ROOT / 'run_canonical650k_leaves.py'),
                               'proof_manifest': fp(ROOT / 'proof-manifest.json'),
                               'case_graph_manifest': fp(ROOT / 'case-graph-manifest.json'),
                               'source_archive_git_blob': '9ed194cc36e302d87ec2fcd57ec08a826ce38121',
                               'source_archive_bytes': 1444898,
                               'source_archive_independently_retrieved': False,
                               'original_leaf_sources_independently_rehashed': sorted(source_by_heap),
                               'other_leaf_source_binding': 'Pinned workflow authenticates archive SHA256; immutable runner checks every original source and guard digest before compilation. Binary archive reader unavailable to this reviewer.'},
             'foundation': {'artifact_id': foundation_audit['artifact_id'],
                            'artifact_sha256': foundation_audit['artifact_sha256'],
                            'receipt': fp(ROOT / 'foundation/foundation.json'),
                            'independent_audit': fp(ROOT / 'foundation/independent_audit.json'),
                            'reduction_compiles_passed': 19, 'stock_lint_receipts_verified': 75,
                            'reductions': foundation_audit['reductions']},
             'collection': {'artifact_id': collection_id['metadata']['id'],
                            'artifact_sha256': collection_id['metadata']['digest'][7:],
                            'receipt': fp(ROOT / 'collection/result.json')},
             'batches': batches, 'leaves': entries,
             'normal_official_acceptance_independently_audited': [pr38] + official,
             'proven_merged_leaves_in_this_packet': [pr38['merge_readback']] + list(merged.values()),
             'newly_observed_main_reductions': read(ROOT / 'registered-children-readback-f897.json'),
             'frontier_snapshot': read(ROOT / 'eligible-frontier-at-mainf897.json'),
             'resource_observations': {'source_seconds_min': progress['minimum_source_seconds'],
                                       'source_seconds_max': progress['maximum_source_seconds'],
                                       'source_maximum_rss_kib': progress['maximum_rss_kib'],
                                       'same_flags_for_matrix': ['-j1', '-DElab.async=false', '-M10000'],
                                       'source_timeout_seconds': 1800, 'fresh_import_timeout_seconds': 300,
                                       'performance_comparison_claimed': False},
             'retention': {'archives_retained': False, 'compiled_objects_retained': False,
                           'remote_writes_performed_by_reviewer': False}}
    write(ROOT / 'FINAL_EVIDENCE.json', final)
    write(ROOT / 'collection/independent_audit.json', {
        'schema': 'independent-submitted56-collection-audit-v1',
        'run_id': RUN, 'head': HEAD, 'artifact_id': collection_id['metadata']['id'],
        'artifact_sha256': collection_id['metadata']['digest'][7:],
        'result': fp(ROOT / 'collection/result.json'), 'exact_batch_receipts_matched': 16,
        'exact_terminal_entries_matched': 56, 'all_source_and_import_exits_zero': True,
        'all_actual_axiom_reports_permitted': True, 'official_acceptance': False,
        'composed_parent_checked': False})
    print(json.dumps({'final_evidence': fp(ROOT / 'FINAL_EVIDENCE.json'),
                      'terminal_checks': 56, 'fresh_import_checks': 56,
                      'normal_official_accepted_prs': [38] + [r['pr'] for r in official],
                      'raw_leaf_sources_independently_rehashed': sorted(source_by_heap)}))


if __name__ == '__main__':
    main()
