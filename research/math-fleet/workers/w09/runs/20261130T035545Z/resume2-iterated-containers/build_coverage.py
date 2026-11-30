from pathlib import Path
import hashlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
INPUTS = [
    (HERE / 'IteratedAffineContainers.lean', 'd450c676c8bb1aba3a90932e93ec6bd2aef5895bde07459da2ded5474a0c343d'),
    (ROOT / 'resume2-block-coordinates/BlockSystemCoordinates.lean', '7c924eca620ef7ca59dfa755c4991f91c89c20d4d0feadfa4060f9a343fd4358'),
    (ROOT / 'resume2-minimal-block/MinimalInvariantRelation.lean', '00446f4f1c96b7f4d5cc17b69be3cdc98b83c11ce401914211ae722203a92209'),
]
parts = ['import Mathlib\n']
for path, expected in INPUTS:
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected, str(path)
    text = data.decode()
    assert text.startswith('import Mathlib\n')
    parts.append(text[len('import Mathlib\n'):])
fragment = ROOT / 'resume2-minimal-block/MinimalBlockPrimitive.inc'
data = fragment.read_bytes()
assert hashlib.sha256(data).hexdigest() == 'c3f1520a9d0004587c2b4bf6d9a6ff97cba03fc290050546f12cbd645f9fd1d8'
parts.append(data.decode())
extension = HERE / 'TransitiveContainerCoverage.inc'
assert hashlib.sha256(extension.read_bytes()).hexdigest() == '72630ca39c99866c2ab057d396c1750c3b3b60e08faaaaacba83d1b04ee58c41'
parts.append(extension.read_text())
output = HERE / 'TransitiveContainerCoverage.lean'
output.write_text('\n'.join(parts))
data = output.read_bytes()
print(output.name, hashlib.sha256(data).hexdigest(), len(data), len(data.splitlines()))
