from pathlib import Path
import hashlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
INPUTS = [
    (ROOT / 'resume2-primitive/PrimitiveSolubleRegular.lean',
     '7a0fef8590b57e91ddf096ccdb246db5feff654360ccf43d93fd09ec87bb4604'),
    (ROOT / 'resume2-block-coordinates/BlockSystemCoordinates.lean',
     '7c924eca620ef7ca59dfa755c4991f91c89c20d4d0feadfa4060f9a343fd4358'),
]
parts = ['import Mathlib\n']
for path, expected in INPUTS:
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected, str(path)
    text = data.decode()
    assert text.startswith('import Mathlib\n')
    parts.append(text[len('import Mathlib\n'):])
core = HERE / 'MinimalInvariantRelation.lean'
assert hashlib.sha256(core.read_bytes()).hexdigest() == '00446f4f1c96b7f4d5cc17b69be3cdc98b83c11ce401914211ae722203a92209'
text = core.read_text()
assert text.startswith('import Mathlib\n')
parts.append(text[len('import Mathlib\n'):])
extension = HERE / 'MinimalBlockPrimitive.inc'
assert hashlib.sha256(extension.read_bytes()).hexdigest() == 'c3f1520a9d0004587c2b4bf6d9a6ff97cba03fc290050546f12cbd645f9fd1d8'
parts.append(extension.read_text())
output = HERE / 'MinimalBlockPrimitive.lean'
output.write_text('\n'.join(parts))
data = output.read_bytes()
print(output.name, hashlib.sha256(data).hexdigest(), len(data), len(data.splitlines()))
