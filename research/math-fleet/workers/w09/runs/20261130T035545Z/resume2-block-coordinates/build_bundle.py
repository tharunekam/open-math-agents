from pathlib import Path
import hashlib

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(__file__).resolve().parent
WREATH_SHA = "291eb746fce100586830388f0313394fd85f80675b3f8112f4c6e8c6ca8c65d2"
BASE_SHA = "7c924eca620ef7ca59dfa755c4991f91c89c20d4d0feadfa4060f9a343fd4358"
BUNDLE_SHA = "80411b962998826215f272a96801f0e62c78fbf2440dce2eb57920b39e6eeb07"

wreath = (ROOT / "resume2-wreath/ConcreteWreathAction.lean").read_bytes()
base = (OUT / "BlockSystemCoordinates.lean").read_bytes()
composition = (OUT / "COMPOSITION.lean.txt").read_bytes()
assert hashlib.sha256(wreath).hexdigest() == WREATH_SHA
assert hashlib.sha256(base).hexdigest() == BASE_SHA
prefix = b"import Mathlib\n"
assert wreath.startswith(prefix) and base.startswith(prefix)
bundle = (
    b"import Mathlib\n\n/-! Standalone block-system wreath embedding bundle.\n"
    b"The frozen concrete wreath body and block-coordinate body occur exactly once.\n"
    b"No Lean elaboration or kernel-acceptance claim is made. -/\n\n"
    + wreath[len(prefix):] + b"\n" + base[len(prefix):] + b"\n" + composition
)
assert hashlib.sha256(bundle).hexdigest() == BUNDLE_SHA
(OUT / "BlockSystemWreathEmbedding.lean").write_bytes(bundle)
print(BUNDLE_SHA)
