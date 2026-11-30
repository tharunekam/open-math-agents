"""Prepare only repository reduction/statement libraries for an isolated diagnostic."""
from pathlib import Path
import hashlib
import os
import re
import shutil

repo = Path.cwd()
fc = Path(os.environ['OMA_FC'])
parent = repo / 'reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean'
data = parent.read_bytes()
assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == \
    '3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6'
for folder, library, prefix in [('reductions', 'OMAReductions', 'R_'),
                                ('statements', 'OMAStatements', 'S_')]:
    # These namespaces are generated from this checkout; rebuild them from source.
    # The pinned Lean and Mathlib cache remains available.
    objects = fc / '.lake/build/lib/lean' / library
    assert not objects.is_symlink(), 'generated object namespace cannot be a symlink'
    if objects.exists():
        shutil.rmtree(objects)
    (fc / library).mkdir(exist_ok=True)
    for source in sorted((repo / folder).glob('*.lean')):
        assert not source.is_symlink()
        module = prefix + re.sub(r'[^A-Za-z0-9]', '_', source.stem) + '.lean'
        shutil.copyfile(source, fc / library / module)
    lakefile = fc / 'lakefile.toml'
    if 'name = "' + library + '"' not in lakefile.read_text():
        with lakefile.open('a') as out:
            out.write('\n[[lean_lib]]\nname = "' + library + '"\nglobs = ["' + library + '.+"]\n')
