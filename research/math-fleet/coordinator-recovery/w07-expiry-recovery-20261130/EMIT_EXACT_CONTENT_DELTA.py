#!/usr/bin/env python3
"""Lossless encoding of already planned text; no coordination transitions."""
import difflib
import hashlib
import json
import sys
from pathlib import Path

old = Path(sys.argv[1]).read_bytes().decode('utf-8')
new = Path(sys.argv[2]).read_bytes().decode('utf-8')
a, b = old.splitlines(keepends=True), new.splitlines(keepends=True)
offsets = [0]
for line in a:
    offsets.append(offsets[-1] + len(line))
edits = []
for op, i, j, k, l in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
    if op != 'equal':
        edits.append({'start': offsets[i], 'end': offsets[j], 'text': ''.join(b[k:l])})
check = old
for e in reversed(edits):
    check = check[:e['start']] + e['text'] + check[e['end']:]
if check != new:
    raise ValueError('lossless text reconstruction failed')
digest = lambda s: hashlib.sha256(s.encode('utf-8')).hexdigest()
print(json.dumps({'encoding': 'unicode-scalar text edits, not state transitions',
    'old_sha256': digest(old), 'new_sha256': digest(new),
    'old_codepoints': len(old), 'new_codepoints': len(new), 'edits': edits}, ensure_ascii=False))
