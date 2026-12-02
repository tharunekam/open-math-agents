"""Assemble the one-file Lean submission from the checked local modules."""

from hashlib import sha256
from pathlib import Path

here = Path(__file__).resolve().parent
modules = (
    "Base", "Quantile", "MeasureTools", "ClipBounds", "Clipping",
    "Profile", "Gap", "Energy", "HaarDistance", "Full",
)
statement = "OMAStatements.S_mo_503885"
header = f"""import {statement}

/-!
# Stability of an almost idempotent probability measure

Source: https://mathoverflow.net/questions/503885
Credit: @tharunekam

A fractional level set at mass two thirds determines a clipped density.
Its translation overlap has a gap, giving a subgroup on which the
probability measure is nearly uniform. The weighted estimates give a
total-variation bound of 233/51 times the convolution defect.
-/

noncomputable section"""

seen = {statement, "Mathlib"}
parts = [header]
for name in modules:
    lines = (here / f"{name}.lean").read_text(encoding="utf-8").splitlines()
    kept = []
    for line in lines:
        if line.startswith("import "):
            dependency = line.removeprefix("import ").strip()
            if dependency not in seen:
                raise ValueError(f"{name} imports unavailable module {dependency}")
        elif line != "noncomputable section":
            kept.append(line)
    parts.append("\n".join(kept).strip())
    seen.add(name)

source = "\n\n".join(parts) + "\n"
expected = "theorem OMA.solution : type_of% @OMA.S_mo_503885.main := by"
if source.count(expected) != 1 or source.count("\nimport "):
    raise ValueError("Unexpected imports or final target")
if any(line.lstrip().startswith("set_option") for line in source.splitlines()):
    raise ValueError("Unexpected checker options")
output = here / "submission" / "proofs" / "mo-503885.lean"
output.parent.mkdir(parents=True, exist_ok=True)
payload = source.encode("utf-8")
output.write_bytes(payload)
print(f"{sha256(payload).hexdigest()}  {output.relative_to(here)}")
