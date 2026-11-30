from pathlib import Path
import hashlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
INPUTS = [
    (ROOT / 'resume2-canonical-affine/CanonicalAffineFamily.lean', '8e1d3b6fc9b770792bfe7ee8b13b91dd8f176ad38b5f614cd2fcb4361a9eb82f'),
    (ROOT / 'resume2-wreath/ConcreteWreathAction.lean', '291eb746fce100586830388f0313394fd85f80675b3f8112f4c6e8c6ca8c65d2'),
    (ROOT / 'resume2-counting/FactorizationChainCount.lean', 'a4277d148c8384f2e61b97e1c3dafc0ff329ca730666f3ecbe756e9322f5830f'),
]
parts = ['import Mathlib\n']
for path, expected in INPUTS:
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected, str(path)
    text = data.decode()
    assert text.startswith('import Mathlib\n')
    parts.append(text[len('import Mathlib\n'):])
extension = HERE / 'IteratedAffineContainers.inc'
assert hashlib.sha256(extension.read_bytes()).hexdigest() == '27d0e01f052541741fe17aedf7a474f28eab72f234f69e91ed3df6ded2db78a7'
parts.append(extension.read_text())
output = HERE / 'IteratedAffineContainers.lean'
output.write_text('\n'.join(parts))
data = output.read_bytes()
print(output.name, hashlib.sha256(data).hexdigest(), len(data), len(data.splitlines()))
