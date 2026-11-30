"""Authenticate explicit MCP artifact downloads in memory; retain text evidence only."""
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent

for item in json.loads(os.environ['OMA_SMALL_ARTIFACTS']):
    meta = item['metadata']
    assert meta['workflow_run']['head_sha'] == item['expected_head']
    assert meta['workflow_run']['id'] == item['expected_run']
    assert meta['name'] == item['expected_name']
    relative = Path(item['output'])
    assert not relative.is_absolute() and '..' not in relative.parts
    output = ROOT / relative
    output.mkdir(parents=True, exist_ok=True)
    with urllib.request.urlopen(item['url'], timeout=60) as response:
        data = response.read(2_000_001)
    assert len(data) <= 2_000_000 and len(data) == meta['size_in_bytes']
    digest = hashlib.sha256(data).hexdigest()
    assert 'sha256:' + digest == meta['digest']
    inventory = {}
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        assert sum(x.file_size for x in archive.infolist()) < 4_000_000
        for member in archive.infolist():
            if member.is_dir():
                continue
            path = Path(member.filename)
            assert not path.is_absolute() and '..' not in path.parts
            assert not stat.S_ISLNK(member.external_attr >> 16)
            assert member.filename not in inventory and path.suffix in {'.json', '.txt', '.log'}
            raw = archive.read(member)
            raw.decode('utf-8')
            inventory[member.filename] = {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}
            destination = output / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            assert not destination.exists()
            destination.write_bytes(raw)
    assert set(inventory) == set(item['expected_members'])
    record = {'metadata': meta, 'digest_verified': True, 'files': inventory,
              'archive_retained': False, 'objects_retained': False}
    (output / 'artifact-integrity.json').write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps({'artifact': meta['id'], 'name': meta['name'], 'digest_verified': True,
                      'files': sorted(inventory)}))
