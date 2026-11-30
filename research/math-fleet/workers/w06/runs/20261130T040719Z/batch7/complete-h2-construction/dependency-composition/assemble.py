#!/usr/bin/env python3
"""Exact local assembly only. Never invokes Lean, a network call, or publication."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[2]
IMPORT = b'import Mathlib\n'
SEPARATOR = b'\n\n'
SOURCE_LIMIT = 262144
GUARD_LIMIT = 65536

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read_pinned(path, expected):
    p = (WORKSPACE / path).resolve()
    if not p.is_relative_to(WORKSPACE):
        raise ValueError('Input escapes the current workspace: ' + path)
    b = p.read_bytes()
    if sha(b) != expected:
        raise ValueError(f'Changed pinned input {path}: expected {expected}, observed {sha(b)}')
    return b

def span(data, start, end):
    return {'byte_range_half_open': [start, end],
            'lines_inclusive': [data[:start].count(b'\n') + 1,
                                data[:end].count(b'\n') + (0 if data[:end].endswith(b'\n') else 1)]}

def top_level_catalog(text):
    """Bounded lexical duplicate check; not a substitute for Lean elaboration."""
    stack, names, seen = [], [], set()
    for line_no, line in enumerate(text.splitlines(), 1):
        ns = re.match(r'^namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$', line)
        sec = re.match(r'^(?:noncomputable\s+)?section(?:\s+([A-Za-z_][A-Za-z0-9_]*))?\s*$', line)
        end = re.match(r'^end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$', line)
        if ns:
            stack.append(('namespace', ns[1]))
        elif sec:
            stack.append(('section', sec[1]))
        elif end:
            if not stack:
                raise ValueError(f'Unmatched end at source line {line_no}')
            kind, name = stack.pop()
            if end[1] and end[1] != name:
                raise ValueError(f'Mismatched namespace/section end at source line {line_no}')
        else:
            m = re.match(r'^(?:(private|protected)\s+)?(?:noncomputable\s+)?'
                         r'(theorem|lemma|def|abbrev|structure|inductive)\s+'
                         r'([A-Za-z_][A-Za-z0-9_\'.]*)', line)
            if not m or m[1] == 'private':
                continue
            prefix = '.'.join(name for kind, name in stack if kind == 'namespace')
            name = m[3]
            full_name = name.removeprefix('_root_.') if name.startswith('_root_.') else '.'.join(filter(None, (prefix, name)))
            if full_name in seen:
                raise ValueError('Duplicate explicit public declaration: ' + full_name)
            seen.add(full_name)
            names.append({'name': full_name, 'kind': m[2], 'source_line': line_no})
    if any(kind == 'namespace' or name is not None for kind, name in stack):
        raise ValueError('Unclosed named namespace/section stack: ' + repr(stack))
    # Lean permits an anonymous noncomputable section to run to the end of a file.
    return names

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--manifest', type=Path, default=HERE / 'COMPONENTS.json')
    ap.add_argument('--output-dir', type=Path, default=HERE / 'assembled')
    ap.add_argument('--guard')
    ap.add_argument('--guard-sha256')
    ap.add_argument('--declarations')
    ap.add_argument('--declarations-sha256')
    args = ap.parse_args()
    out = args.output_dir.resolve()
    if not out.is_relative_to(HERE):
        raise ValueError('Outputs must remain in the isolated final_h2_assembly directory.')
    spec_bytes = args.manifest.read_bytes()
    config = json.loads(spec_bytes)
    adapter_path = WORKSPACE / config['pure_adapter']['path']
    read_pinned(config['pure_adapter']['path'], config['pure_adapter']['sha256'])
    module_spec = importlib.util.spec_from_file_location('fleet_final_pure_adapter', adapter_path)
    adapter = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(adapter)
    if adapter.MAX_SOURCE_BYTES != SOURCE_LIMIT or adapter.MAX_GUARD_BYTES != GUARD_LIMIT:
        raise ValueError('Pinned adapter size limits differ from the documented limits.')
    source = b''
    records, provided, original_by_id = [], set(), {}
    for item in config['components']:
        missing = set(item.get('requires', [])) - provided
        if missing:
            raise ValueError(f'{item["id"]} precedes its dependencies: {sorted(missing)}')
        raw = read_pinned(item['path'], item['sha256'])
        original_by_id[item['id']] = raw
        start = 0
        if item['selection'] == 'remove_leading_mathlib_import':
            if not raw.startswith(IMPORT):
                raise ValueError('No exact leading import to remove: ' + item['path'])
            start = len(IMPORT)
        elif item['selection'] != 'whole':
            raise ValueError('Unsupported selection: ' + item['selection'])
        selected = raw[start:]
        if records:
            source += SEPARATOR
        output_start = len(source)
        source += selected
        records.append({'id': item['id'], 'path': item['path'],
                        'original_sha256': sha(raw), 'original_bytes': len(raw),
                        'selection': item['selection'], 'original_range': span(raw, start, len(raw)),
                        'selected_sha256': sha(selected), 'selected_bytes': len(selected),
                        'output_range': span(source, output_start, len(source)),
                        'requires': item.get('requires', []), 'provides': item.get('provides', [item['id']])})
        provided.update(item.get('provides', [item['id']]))
    if len(source) > SOURCE_LIMIT:
        raise ValueError(f'Source exceeds 256 KiB: {len(source)} > {SOURCE_LIMIT}')
    code = adapter.check_source_policy(source, 'source')
    catalog = top_level_catalog(code)
    embedded = []
    for item in config['embedded_dependencies']:
        raw = read_pinned(item['path'], item['sha256'])
        if not raw.startswith(IMPORT):
            raise ValueError('Embedded reference has no exact Mathlib import: ' + item['path'])
        body = raw[len(IMPORT):]
        container = original_by_id[item['provided_in']]
        if container.count(body) != 1:
            raise ValueError('Embedded dependency is missing or nonunique: ' + item['path'])
        offset = container.index(body)
        record = next(r for r in records if r['id'] == item['provided_in'])
        output_offset = record['output_range']['byte_range_half_open'][0] + offset - record['original_range']['byte_range_half_open'][0]
        if source[output_offset:output_offset+len(body)] != body:
            raise ValueError('Embedded source-to-output range mismatch')
        embedded.append({'path': item['path'], 'original_sha256': sha(raw), 'original_bytes': len(raw),
                         'selected_sha256': sha(body), 'selected_bytes': len(body),
                         'original_range': span(raw, len(IMPORT), len(raw)),
                         'provided_in': item['provided_in'],
                         'container_range': span(container, offset, offset+len(body)),
                         'output_range': span(source, output_offset, output_offset+len(body)),
                         'reason_not_appended_again': 'Exact reference body already occurs once in the selected container.'})
    report = {'status': 'SOURCE_ASSEMBLY_ONLY_NOT_COMPILER_EVIDENCE',
              'repository': 'tharunekam/open-math-agents',
              'input_manifest_sha256': sha(spec_bytes), 'source_sha256': sha(source),
              'source_bytes': len(source), 'source_limit_bytes': SOURCE_LIMIT,
              'remaining_source_bytes': SOURCE_LIMIT-len(source),
              'source_policy': 'PASS', 'explicit_public_declaration_duplicate_check': 'PASS',
              'catalog_scope': 'Lexical scan of explicit public declarations, not generated declarations or Lean type checking.',
              'public_declaration_count': len(catalog), 'selections': records,
              'embedded_dependencies': embedded, 'omitted_fragments': config['omitted_fragments'],
              'component_order_dependencies': 'PASS', 'separator_hex': SEPARATOR.hex(),
              'compiler_invocations': 0, 'network_calls': 0,
              'proof_bytes_edited': False, 'source_files_modified': False}
    guard_args = [args.guard, args.guard_sha256, args.declarations, args.declarations_sha256]
    extra = {}
    if any(guard_args):
        if not all(guard_args):
            raise ValueError('Supply all four guard/declarations path and hash options together.')
        guard = read_pinned(args.guard, args.guard_sha256)
        declarations_bytes = read_pinned(args.declarations, args.declarations_sha256)
        declarations = json.loads(declarations_bytes)
        if len(guard) > GUARD_LIMIT:
            raise ValueError('Guard exceeds the 64 KiB adapter limit.')
        names = [d[k] for d in declarations for k in ('name', 'guard_name')]
        if len(names) != len(set(names)):
            raise ValueError('Duplicate source/guard declaration names in the supplied map.')
        assembled, audit = adapter.assembled_bytes({'declarations': declarations}, source, guard)
        extra = {'guard.lean': guard, 'declarations.json': declarations_bytes,
                 'assembled.lean': assembled, 'axiom-commands.lean': audit}
        report['guard_binding'] = {'path': args.guard, 'sha256': sha(guard), 'bytes': len(guard),
                                   'declarations_path': args.declarations,
                                   'declarations_sha256': sha(declarations_bytes),
                                   'assembled_sha256': sha(assembled), 'audit_sha256': sha(audit),
                                   'expected_paired_axiom_reports': len(names),
                                   'adapter_policy': 'PASS'}
    out.mkdir(parents=True, exist_ok=True)
    (out / 'source.lean').write_bytes(source)
    (out / 'ASSEMBLY_MANIFEST.json').write_text(json.dumps(report, indent=2)+'\n')
    (out / 'PUBLIC_DECLARATIONS.json').write_text(json.dumps(catalog, indent=2)+'\n')
    for name, b in extra.items():
        (out / name).write_bytes(b)
    print(json.dumps({'source_path': str(out / 'source.lean'), 'source_sha256': sha(source),
                      'source_bytes': len(source), 'remaining_source_bytes': SOURCE_LIMIT-len(source),
                      'public_declarations': len(catalog), 'policy': 'PASS', 'compiler_invocations': 0}, indent=2))

if __name__ == '__main__':
    main()
