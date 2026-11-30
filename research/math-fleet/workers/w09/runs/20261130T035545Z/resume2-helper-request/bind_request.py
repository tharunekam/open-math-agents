"""Build and statically validate the exact request; never contact GitHub or Lean.

Run only after the two guard files have been committed and independently
read back at the supplied commit. This script binds that real immutable
commit; it does not assert that an arbitrary supplied commit contains them.
"""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys


def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def blob_id(raw: bytes) -> str:
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def write_json(path: Path, value) -> None:
    path.write_text(json.dumps(value, indent=2) + '\n')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--guard-commit', required=True)
    args = parser.parse_args()
    if re.fullmatch(r'[0-9a-f]{40}', args.guard_commit) is None:
        parser.error('--guard-commit must be the actual 40-character immutable commit')

    root = Path(__file__).resolve().parent
    packet = json.loads((root / 'PACKET_INPUTS.json').read_text())
    adapter_file = root / 'adapter/verify.py'
    assert digest(adapter_file.read_bytes()) == packet['adapter']['sha256']
    assert blob_id(adapter_file.read_bytes()) == packet['adapter']['git_blob']
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location('reviewed_helper_adapter', adapter_file)
    adapter = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(adapter)

    helpers = []
    checks = []
    total_bytes = 0
    assembled_dir = root / 'assembled'
    assembled_dir.mkdir(exist_ok=True)
    for item in packet['helpers']:
        source = (root / item['source_local']).read_bytes()
        guard = (root / item['guard_local']).read_bytes()
        guard_ref = {'commit': args.guard_commit, **item['guard_identity']}
        request_helper = {
            'id': item['id'], 'source': item['source'], 'guard': guard_ref,
            'declarations': item['declarations'],
        }
        adapter.verify_blob(item['source'], source, '100644', blob_id(source),
                            adapter.MAX_SOURCE_BYTES)
        adapter.verify_blob(guard_ref, guard, '100644', blob_id(guard),
                            adapter.MAX_GUARD_BYTES)

        # Independently compare every explicit theorem statement. Qualification
        # and whitespace are the only normalizations applied; assumptions stay.
        def headers(text):
            return {
                match.group(1): re.sub(r'\s+', '', match.group(2))
                for match in re.finditer(r'^theorem (\w+)([\s\S]*?)\s:=', text, re.M)
            }
        source_headers = headers(source.decode())
        guard_headers = headers(guard.decode().replace(
            '_root_.' + item['source_namespace'] + '.', ''))
        assert source_headers == guard_headers
        assert len(source_headers) == len(item['declarations'])

        assembled, audit = adapter.assembled_bytes(request_helper, source, guard)
        assembly_file = assembled_dir / (item['id'] + '.lean')
        audit_file = assembled_dir / (item['id'] + '.audit.txt')
        assembly_file.write_bytes(assembled)
        audit_file.write_bytes(audit)
        assert len(audit.decode().splitlines()) == 2 * len(item['declarations'])
        total_bytes += len(source) + len(guard)
        helpers.append(request_helper)
        checks.append({
            'id': item['id'], 'source_sha256': digest(source),
            'guard_sha256': digest(guard), 'source_policy': 'pass',
            'guard_policy': 'pass', 'explicit_headers_match': True,
            'root_qualified_source_references': 'pass',
            'declaration_pairs': len(item['declarations']),
            'expected_actual_axiom_reports': 2 * len(item['declarations']),
            'assembled_path': str(assembly_file.relative_to(root)),
            'assembled_sha256': digest(assembled), 'assembled_bytes': len(assembled),
            'audit_suffix_path': str(audit_file.relative_to(root)),
            'audit_suffix_sha256': digest(audit),
        })
    assert total_bytes <= adapter.MAX_BATCH_BYTES

    request = {
        'schema_version': 1, 'request_id': packet['request_id'],
        'purpose': 'kernel_helper', 'source_repository': packet['repository'],
        'helpers': helpers,
    }
    request_raw = (json.dumps(request, indent=2) + '\n').encode()
    assert adapter.validate_request(request_raw) == request
    (root / 'request.json').write_bytes(request_raw)
    preflight = {
        'status': 'pass_schema_policy_exact_types_and_assembly_only',
        'adapter_git_blob': packet['adapter']['git_blob'],
        'adapter_sha256': packet['adapter']['sha256'],
        'adapter_source_commit': packet['adapter']['commit'],
        'request_sha256': digest(request_raw),
        'request_git_blob': blob_id(request_raw),
        'verification_key': adapter.verification_key(request),
        'guard_commit': args.guard_commit,
        'remote_guard_existence_check': 'Required external readback; not performed by this offline script.',
        'runtime_pins': adapter.PINS,
        'source_plus_guard_bytes': total_bytes,
        'helper_count': len(helpers),
        'declaration_pairs': sum(len(h['declarations']) for h in helpers),
        'expected_actual_axiom_reports': sum(c['expected_actual_axiom_reports'] for c in checks),
        'allowed_axioms': sorted(adapter.ALLOWED_AXIOMS),
        'checks': checks,
        'lean_invoked': False, 'workflow_dispatched': False, 'github_mutations': 0,
        'kernel_checked': False, 'official_checked': False, 'catalog_acceptance': False,
        'new_mathematical_result_claimed': False,
    }
    write_json(root / 'ADAPTER_PREFLIGHT.json', preflight)

    # The manifest does not include itself or a later independent review.
    files = []
    for path in sorted(root.rglob('*')):
        if not path.is_file() or '__pycache__' in path.parts:
            continue
        if path.name in {'PACKET_MANIFEST.json', 'REVIEW.json', 'REVIEW.md'}:
            continue
        raw = path.read_bytes()
        files.append({'path': str(path.relative_to(root)), 'bytes': len(raw),
                      'sha256': digest(raw), 'git_blob': blob_id(raw)})
    manifest = {
        'repository': packet['repository'],
        'request_id': packet['request_id'],
        'status': 'request_prepared_not_submitted_or_compiled',
        'request_sha256': digest(request_raw),
        'guard_commit': args.guard_commit,
        'intended_pr_base': 'research/math-fleet/w10',
        'intended_pr_changed_paths': ['research/math-fleet/helper-verifier/request.json'],
        'files': files,
    }
    write_json(root / 'PACKET_MANIFEST.json', manifest)
    print(json.dumps({
        'request_sha256': digest(request_raw),
        'verification_key': adapter.verification_key(request),
        'manifest_sha256': digest((root / 'PACKET_MANIFEST.json').read_bytes()),
        'declaration_pairs': preflight['declaration_pairs'],
        'expected_actual_axiom_reports': preflight['expected_actual_axiom_reports'],
        'checks': checks,
        'lean_invoked': False,
    }, indent=2))


if __name__ == '__main__':
    main()
