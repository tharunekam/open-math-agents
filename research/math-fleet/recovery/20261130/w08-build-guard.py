"""Assemble a byte-pinned W08 source plus explicit guards; does not run Lean."""

import argparse
import hashlib
from pathlib import Path


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path, help="Exact CollisionBudget.lean downloaded at the reviewed commit")
parser.add_argument("output", type=Path, help="New isolated audit module; must not exist")
args = parser.parse_args()
data = args.source.read_bytes()
expected_blob = "9bb6440afaf9b962473406ef884e4c22fd0778ea"
expected_sha256 = "8581337f2dd89aaa7a3e0b098fecb382eff0f4b4016cc3dbdcfe242b9a25ec22"
blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
if blob != expected_blob or hashlib.sha256(data).hexdigest() != expected_sha256:
    raise SystemExit("Refusing source whose exact bytes differ from the reviewed Git blob/SHA256")
guards = Path(__file__).with_name("w08-CollisionBudget.guards.lean").read_bytes()
output = data + b"\n" + guards
with args.output.open("xb") as destination:
    destination.write(output)
print(f"Assembled {len(output)} bytes; SHA256 {hashlib.sha256(output).hexdigest()}; Lean was not run")
