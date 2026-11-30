#!/usr/bin/env python3
"""Reassemble the frozen standalone candidate without invoking Lean."""
from pathlib import Path
import hashlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
INPUTS = [
    (ROOT / "resume2-labelled-orbit-containers/LabelledOrbitContainers.lean", "7eacdf8cb79441ead7d62f02d950bd86ab5f39074ee97ed4bb045d0a45caaafd", True),
    (ROOT / "resume2-counting/BoundedOrbitExponent.lean", "13042841c7038cbb93e0c9095e00b519bd7ac0e0360092fda5a036ba40d0dbb9", True),
    (HERE / "ElementaryContainerOverhead.lean", "220972c5d8d61e55624fbe4a3df87559c294fd591bed14ecc3de389edd4f5ab9", True),
    (HERE / "GlobalSolubleCountTransfer.inc", "d0bf669eaeccfe7eb8460cda9868215540e7f8fff5732ba59894d942b8d0b611", False),
]
bodies = []
for path, expected, imported in INPUTS:
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected, path
    text = data.decode()
    if imported:
        assert text.startswith("import Mathlib\n")
        text = text[len("import Mathlib\n"):]
    bodies.append(text.strip())
result = "import Mathlib\n\n" + "\n\n".join(bodies) + "\n"
assert hashlib.sha256(result.encode()).hexdigest() == "4762ecfdd6199b03dbdd1d1c8a4e2adf58259b509f77ae574acc3d69958af351"
(HERE / "GlobalSolubleCountTransfer.lean").write_text(result)
print("Frozen standalone candidate reassembled exactly.")
