"""Independently audit available source/fresh-import terminal receipts and guards."""
from datetime import datetime
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
FLAGS = ['lake', 'env', 'lean', '-j1', '-DElab.async=false', '-M10000']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
DECL = re.compile(r"^'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$", re.M)


def fp(value):
    data = value.read_bytes() if isinstance(value, Path) else value
    return {'bytes': len(data), 'sha256': sha256(data).hexdigest()}


def read(path):
    return json.loads(path.read_text())


def flat(text):
    return ' '.join(text.split())


def check_stage(folder, inventory, heap, phase, stage, target):
    stem = f'Canonical650kLeaf{heap}'
    relative = f'leaf-{heap}/{phase}'
    log, metrics = folder / (relative + '.log'), folder / (relative + '.time')
    assert fp(log) == stage['log'] == inventory[relative + '.log']
    assert fp(metrics) == stage['resources'] == inventory[relative + '.time']
    argv = FLAGS + (['-o', '.lake/build/lib/lean/' + stem + '.olean', stem + '.lean']
                    if phase == 'source' else [stem + 'Guard.lean'])
    command = stage['command']
    assert command[:3] == ['/usr/bin/time', '-v', '-o'] and command[4:] == argv
    assert Path(command[3]).name == phase + '.time'
    timeout = 1800 if phase == 'source' else 300
    assert type(stage['exit_code']) is int and stage['exit_code'] == 0
    assert stage['timeout_seconds'] == timeout and 0 <= stage['elapsed_seconds'] < timeout + 1
    assert datetime.fromisoformat(stage['started_utc']) <= datetime.fromisoformat(stage['finished_utc'])
    text = log.read_text()
    assert not re.search(r'(?im)\berror:|\bsorryAx\b|\buses [\'`]sorry[\'`]', text)
    matches = DECL.findall(text)
    assert len(matches) == 1 and matches[0][0] == 'OMA.solution'
    axioms = [x.strip() for x in matches[0][1].split(',') if x.strip()]
    assert len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED
    assert sorted(axioms) == stage['axioms']
    assert len(re.findall(r'^OMA\.solution\s*:', text, re.M)) == 2
    assert re.search(r'^OMA\.solution\s*:\s*' + re.escape(target) + r'\s*$', text, re.M)
    resources = metrics.read_text()
    assert re.search(r'^\s*Exit status: 0\s*$', resources, re.M)
    rss = int(re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)', resources)[1])
    return {'exit_code': 0, 'elapsed_seconds': stage['elapsed_seconds'], 'maximum_rss_kib': rss,
            'axioms': sorted(axioms), 'named_type_printed': True, 'two_typed_checks_printed': True}


def main():
    foundation = read(ROOT / 'foundation/foundation.json')
    graph = read(ROOT / 'case-graph-manifest.json')
    proofs = read(ROOT / 'proof-manifest.json')
    plans = {row['heap']: row for row in proofs['proofs']}
    scope = {row['heap']: row for row in graph['terminals']}
    old = ROOT.parents[1] / 'continuation_math/canonical650k/registered_parent.lean'
    parent = old.read_text()
    parent_h1 = re.search(r'def H1 : Prop :=\n(.*?)(?=\n\ndef H2)', parent, re.S)[1]
    quantifier = '∀ r : Fin 217 → Bool,'
    assert flat(parent_h1).startswith(quantifier)
    canonical_tail = flat(parent_h1)[len(quantifier):].strip()
    all_entries, batch_results = [], []
    for folder in sorted((ROOT / 'batches').glob('batch-*')):
        if not (folder / 'receipt.json').is_file():
            continue
        identity = read(folder / 'artifact-integrity.json')
        assert identity['digest_verified'] and not identity['objects_retained']
        assert identity['metadata']['workflow_run']['head_sha'] == foundation['provenance']['run_head']
        assert identity['metadata']['workflow_run']['id'] == int(foundation['provenance']['run_id'])
        inventory = identity['files']
        receipt = read(folder / 'receipt.json')
        assert fp(folder / 'receipt.json') == inventory['receipt.json']
        assert receipt['schema'] == 'canonical650k-leaf-batch-v1'
        assert receipt['provenance'] == foundation['provenance']
        assert receipt['foundation_sha256'] == fp(ROOT / 'foundation/foundation.json')['sha256']
        index = receipt['batch']; assert type(index) is int and folder.name == f'batch-{index:02d}'
        assert receipt['heaps'] == foundation['batches'][index]
        assert [e['heap'] for e in receipt['entries']] == receipt['heaps'][:len(receipt['entries'])]
        assert receipt['official_acceptance'] is False
        entries = []
        for entry in receipt['entries']:
            heap = entry['heap']; assert type(heap) is int
            row, original_scope = plans[heap], scope[heap]
            assert all(entry[k] == row[k] for k in ['heap', 'path', 'target', 'parent_import', 'native_actions'])
            assert entry['source'] == {'bytes': row['source_bytes'], 'sha256': row['source_sha256']}
            stem = f'Canonical650kLeaf{heap}'
            guardpath = folder / f'leaf-{heap}/{stem}Guard.lean'
            imported = guardpath.read_bytes()
            assert fp(imported) == entry['import_source'] == inventory[f'leaf-{heap}/{stem}Guard.lean']
            prefix = f'import {stem}\n\n'.encode()
            assert imported.startswith(prefix)
            guard = imported[len(prefix):]
            assert fp(guard) == entry['guard'] and fp(guard)['sha256'] == row['guard_sha256']
            first = f"#check (_root_.OMA.solution : _root_.{row['target']})\n#check (_root_.OMA.solution :\n"
            last = ')\n#print axioms _root_.OMA.solution\n'
            text = guard.decode(); assert text.startswith(first) and text.endswith(last)
            body = text[len(first):-len(last)].strip()
            assert sha256(body.encode()).hexdigest() == row['conditional_statement_sha256']
            colors = ' '.join(f"r (Fin.ofNat 217 {a['point']}) = {str(a['red']).lower()} →" for a in original_scope['assumptions'])
            assert flat(body) == quantifier + ' ' + colors + ' ' + canonical_tail
            assert entry['augmented_source']['bytes'] == entry['source']['bytes'] + 1 + len(guard)
            assert re.fullmatch(r'[0-9a-f]{64}', entry['augmented_source']['sha256'])
            source_bytes_independent = False
            if heap == 3 and (ROOT / 'pr38/proof.lean').exists():
                raw = (ROOT / 'pr38/proof.lean').read_bytes()
                assert fp(raw) == entry['source'] and fp(raw + b'\n' + guard) == entry['augmented_source']
                source_bytes_independent = True
            source = check_stage(folder, inventory, heap, 'source', entry['source_check'], row['target'])
            imported_result = check_stage(folder, inventory, heap, 'import', entry['import_check'], row['target'])
            assert source['axioms'] == imported_result['axioms']
            assert entry['source_check']['finished_utc'] <= entry['import_check']['started_utc']
            assert entry['objects']
            for name, value in entry['objects'].items():
                assert re.fullmatch(re.escape(stem) + r'\.olean(?:\.[A-Za-z0-9_-]+)?', name)
                assert inventory[f'leaf-{heap}/objects/{name}'] == value
            entries.append({'heap': heap, 'target': row['target'], 'source': entry['source'],
                            'guard': entry['guard'], 'augmented_source': entry['augmented_source'],
                            'literal_statement_and_color_prefix_independently_verified': True,
                            'original_source_bytes_independently_retrieved': source_bytes_independent,
                            'source_binding': 'Exact source digest enforced by immutable executed runner; source archive reader unavailable' if not source_bytes_independent else 'Exact PR source bytes independently rehashed',
                            'source_check': source, 'fresh_import_check': imported_result,
                            'objects_independently_hashed_from_zip': entry['objects'],
                            'official_acceptance_from_matrix': False})
        passed = receipt['kernel_verified_batch'] is True
        if passed:
            assert len(entries) == len(receipt['heaps']) and 'error' not in receipt
        result = {'schema': 'independent-submitted56-batch-audit-v1', 'batch': index,
                  'run_id': 46372047914, 'head': foundation['provenance']['run_head'],
                  'artifact_id': identity['metadata']['id'], 'artifact_sha256': identity['metadata']['digest'][7:],
                  'receipt': fp(folder / 'receipt.json'), 'complete_batch_passed': passed,
                  'completed_leaf_count': len(entries), 'expected_heaps': receipt['heaps'],
                  'entries': entries, 'official_acceptance': False,
                  'failure_record': receipt.get('error')}
        (folder / 'independent_audit.json').write_text(json.dumps(result, indent=2) + '\n')
        batch_results.append({'batch': index, 'passed': passed, 'completed': [e['heap'] for e in entries],
                              'audit_sha256': fp(folder / 'independent_audit.json')['sha256']})
        all_entries.extend(entries)
    ids = [e['heap'] for e in all_entries]
    assert len(ids) == len(set(ids)) and set(ids) <= plans.keys()
    result = {'schema': 'independent-submitted56-progress-v1', 'run_id': 46372047914,
              'head': foundation['provenance']['run_head'], 'required_leaves': 56,
              'independently_audited_completed_leaves': len(ids), 'completed_heaps': sorted(ids),
              'remaining_heaps': sorted(plans.keys() - set(ids)), 'batches': batch_results,
              'minimum_source_seconds': min((e['source_check']['elapsed_seconds'] for e in all_entries), default=None),
              'maximum_source_seconds': max((e['source_check']['elapsed_seconds'] for e in all_entries), default=None),
              'maximum_rss_kib': max((e['source_check']['maximum_rss_kib'] for e in all_entries), default=None),
              'complete_collection_audited': False, 'official_acceptance_from_matrix': False}
    (ROOT / 'PROGRESS.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
