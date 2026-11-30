"""Authenticate MCP-provided archive URLs in memory, retaining only small evidence."""
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import stat
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent / 'batches'
HEAD = '395c43b6410b74470a4ffdd0af6e6be0d4bea779'

for item in json.loads(os.environ['OMA_SUBMITTED_BATCHES']):
    metadata = item['metadata']
    assert metadata['workflow_run']['head_sha'] == HEAD
    assert metadata['workflow_run']['id'] == 46372047914
    assert metadata['name'] == f"batch-{item['batch']:02d}"
    folder = ROOT / metadata['name']
    folder.mkdir(parents=True, exist_ok=False)
    with urllib.request.urlopen(item['url'], timeout=60) as response:
        archive = response.read()
    assert len(archive) == metadata['size_in_bytes']
    assert 'sha256:' + sha256(archive).hexdigest() == metadata['digest']
    inventory = {}
    with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
        assert sum(entry.file_size for entry in zipped.infolist()) < 150_000_000
        for entry in zipped.infolist():
            if entry.is_dir():
                continue
            name = Path(entry.filename)
            assert not name.is_absolute() and '..' not in name.parts
            assert not stat.S_ISLNK(entry.external_attr >> 16)
            assert entry.filename not in inventory
            data = zipped.read(entry)
            inventory[entry.filename] = {'bytes': len(data), 'sha256': sha256(data).hexdigest()}
            if name.suffix in {'.json', '.log', '.time', '.lean'}:
                output = folder / name
                output.parent.mkdir(parents=True, exist_ok=True)
                output.write_bytes(data)
    (folder / 'artifact-integrity.json').write_text(json.dumps({
        'metadata': metadata, 'digest_verified': True, 'archive_retained': False,
        'objects_retained': False, 'files': inventory}, indent=2) + '\n')
    receipt = json.loads((folder / 'receipt.json').read_text())
    print(json.dumps({'batch': item['batch'], 'digest_verified': True,
                      'reported_batch_complete': receipt['kernel_verified_batch'],
                      'heaps': receipt['heaps'], 'entries': len(receipt['entries'])}), flush=True)
