from pathlib import Path
import hashlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
INPUTS = [
    (ROOT / 'resume2-iterated-containers/TransitiveContainerCoverage.lean', 'd89905b8fe3d0baa9c559ab47c1ac6e1e9f1f46611c8f894d37d9d88ee23a41c'),
    (ROOT / 'resume2-counting/LabelledPartitionCount.lean', '23fe60aef00f829c01d5b495ce550e08f495e70aeced28cd595e0db1323db2c4'),
]
parts = ['import Mathlib\n']
for path, expected in INPUTS:
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected, str(path)
    text = data.decode()
    assert text.startswith('import Mathlib\n')
    parts.append(text[len('import Mathlib\n'):])
extension = HERE / 'LabelledOrbitFamilyCount.inc'
assert hashlib.sha256(extension.read_bytes()).hexdigest() == 'de0695e4ed565834273d9490020e7e8240df83324696b677604d56e8bf5f5d94'
parts.append(extension.read_text())
output = HERE / 'LabelledOrbitFamilyCount.lean'
output.write_text('\n'.join(parts))
data = output.read_bytes()
print(output.name, hashlib.sha256(data).hexdigest(), len(data), len(data.splitlines()))
