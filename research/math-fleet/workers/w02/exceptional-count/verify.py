"""Check the six research lemmas against immutable owner proof and reduction bytes."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from datetime import datetime, timezone

ROOT = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
OUT = ROOT / "evidence"
FC = ROOT / "fc"
OWNER = "tharunekam/open-math-agents"
W02 = "refs/heads/research/math-fleet/w02"
FROZEN_VERIFIER = "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8"
ACCEPTED_HEAD = "74b5efb5646f9b8835085af94ec7289d431e16b0"
PARENT_HEAD = "e191f84ed55c2358d609a1160837cbc1397e06bd"
ACCEPTED_PATH = "proofs/Erdos1013.erdos_1013.parts.ii.R2.H1.lean"
PARENT_PATH = "reductions/Erdos1013.erdos_1013.parts.ii.R2.lean"
RESEARCH = "research/math-fleet/workers/w02/exceptional-count"
WORKFLOW = ".github/workflows/math-fleet-w02-exceptional-count.yml"
MODULE = "FleetResearchReplay.AcceptedBounds"
REVIEW_HASHES = {
    "Erdos1013ExceptionalCount.lean": "e9438ae340c42d021d92ebc78bd9d428aceb11affceb777e364876c10717c959",
    "IndependentGuards.lean": "98e194206cbdbd2d58389b20efdaf415ae775b87bd007fb7e3dfa223d7f185ed",
    "AcceptedBounds.append.lean": "b70de310cfa1ba219c3a763f34e3f4a111e84bd6918bdd84fc6c1909ad79da4e",
}
THEOREMS = [
    "jumpCount_eq_sum", "jumpCount_product", "eventually_no_jump_iff_stable",
    "h2_iff_counts_stabilize", "h3_jumpCount_product", "h3_jumpCount_log",
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def write_json(name, value):
    OUT.mkdir(exist_ok=True)
    (OUT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def trusted_adapter():
    control = ROOT / "control"
    path = control / "research/math-fleet/verifier/verify.py"
    require(sha(path.read_bytes()) == "dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c",
            "frozen adapter bytes differ")
    spec = importlib.util.spec_from_file_location("frozen_verifier", path)
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    verifier.head(control, FROZEN_VERIFIER)
    return verifier


def read_blob(verifier, repo, path, expected=None):
    entry = verifier.git(repo, "ls-tree", "HEAD", "--", path).stdout.decode().strip().split(None, 3)
    require(len(entry) == 4 and entry[:2] == ["100644", "blob"] and entry[3] == path, "unexpected file: " + path)
    blob = verifier.git(repo, "show", "HEAD:" + path).stdout
    require(entry[2] == verifier.blob_id(blob) and blob == (repo / path).read_bytes(), "checkout bytes differ: " + path)
    if expected:
        require(entry[2] == expected, "unexpected Git blob: " + path)
    return blob, entry[2]


def prepare():
    v = trusted_adapter()
    require(os.environ["GITHUB_REPOSITORY"] == OWNER and os.environ["GITHUB_REF"] == W02 and
            os.environ["GITHUB_EVENT_NAME"] == "push", "unexpected execution context")
    source, accepted, parent = (ROOT / p for p in ("source", "accepted", "parent"))
    v.head(source, os.environ["GITHUB_SHA"])
    v.head(accepted, ACCEPTED_HEAD)
    v.head(parent, PARENT_HEAD)
    v.check_fc_pins()
    proof, proof_blob = read_blob(v, accepted, ACCEPTED_PATH, "37eb99e44530cb498595f9499bad56b0913eef81")
    require(sha(proof) == "c0262de13ca69107971524225a685e22ae26ee4e72c307e6767b8fb458acb5a3", "accepted proof mismatch")
    red, red_blob = read_blob(v, parent, PARENT_PATH, "e7be8de4faaf2eb62839ea36be8fc5ea1207e753")
    OUT.mkdir(exist_ok=True)
    (OUT / "ReducedParent.lean").write_bytes(red)
    (OUT / "AcceptedProof.lean").write_bytes(proof)
    files = {}
    for name, expected in REVIEW_HASHES.items():
        data, git_blob = read_blob(v, source, RESEARCH + "/" + name)
        require(sha(data) == expected, "unreviewed input bytes: " + name)
        (OUT / name).write_bytes(data)
        files[name] = {"git_blob": git_blob, "sha256": expected}
    accepted_module = proof + (OUT / "AcceptedBounds.append.lean").read_bytes()
    guarded = (OUT / "Erdos1013ExceptionalCount.lean").read_bytes() + b"\n" + (OUT / "IndependentGuards.lean").read_bytes()
    (OUT / "AcceptedBounds.lean").write_bytes(accepted_module)
    (OUT / "GuardedHelper.lean").write_bytes(guarded)
    write_json("provenance.json", {
        "owner": OWNER, "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "proof_dependency_commit": ACCEPTED_HEAD,
        "proof_dependency_blob": proof_blob, "proof_dependency_sha256": sha(proof),
        "parent_reduction_commit": PARENT_HEAD, "parent_reduction_blob": red_blob,
        "frozen_adapter_commit": FROZEN_VERIFIER, "source_files": files, "guarded_sha256": sha(guarded),
        "accepted_module_sha256": sha(accepted_module), "workflow_sha256": sha((source / WORKFLOW).read_bytes()),
        "driver_sha256": sha((source / RESEARCH / "verify.py").read_bytes()),
    })


def run_lean(name, args):
    lake = Path(os.environ["ELAN_HOME"]) / "bin/lake"
    cmd = [str(lake), *args]
    start = datetime.now(timezone.utc).isoformat()
    with (OUT / (name + ".log")).open("wb") as log:
        result = subprocess.run(cmd, cwd=FC, stdout=log, stderr=subprocess.STDOUT, timeout=1200)
    write_json(name + ".json", {"argv": cmd, "exit_code": result.returncode, "started_at": start,
                               "finished_at": datetime.now(timezone.utc).isoformat()})
    require(result.returncode == 0, name + " failed, see " + name + ".log")


def check():
    v = trusted_adapter()
    provenance = json.loads((OUT / "provenance.json").read_bytes())
    require(sha((OUT / "GuardedHelper.lean").read_bytes()) == provenance["guarded_sha256"], "guarded source changed")
    require(sha((OUT / "AcceptedBounds.lean").read_bytes()) == provenance["accepted_module_sha256"], "dependency changed")
    for directory, name, source in (("OMAReductions", "R_Erdos1013_erdos_1013_parts_ii_R2", "ReducedParent.lean"),
                                    ("FleetResearchReplay", "AcceptedBounds", "AcceptedBounds.lean")):
        (FC / directory).mkdir(exist_ok=True)
        with (FC / directory / (name + ".lean")).open("xb") as destination:
            destination.write((OUT / source).read_bytes())
        with (FC / "lakefile.toml").open("a") as lakefile:
            lakefile.write(f'\n[[lean_lib]]\nname = "{directory}"\nglobs = ["{directory}.+"]\n')
    run_lean("dependency-build", ["build", MODULE])
    run_lean("kernel", ["env", "lean", str(OUT / "GuardedHelper.lean")])
    log = (OUT / "kernel.log").read_text()
    reports = {}
    for decl in THEOREMS:
        theorem = "Erdos1013Exceptional." + decl
        axioms, printed = v.axioms_from_log(log, theorem)
        reports[theorem] = {"axioms": axioms, "actual_report": printed}
    require(sha((OUT / "GuardedHelper.lean").read_bytes()) == provenance["guarded_sha256"], "source changed during check")
    require(sha((FC / "FleetResearchReplay/AcceptedBounds.lean").read_bytes()) == provenance["accepted_module_sha256"],
            "dependency changed during build")
    require("sorryAx" not in log, "forbidden axiom in kernel log")
    write_json("result.json", {"scope":"research_helper", "accepted":True, "claims_catalog_closure":False,
                               "source_commit":provenance["source_commit"], "guarded_sha256":provenance["guarded_sha256"],
                               "dependency_exit_code":0, "kernel_exit_code":0, "reports":reports})


def report():
    for name in ("provenance.json","environment.json","dependency-build.json","kernel.json",
                 "dependency-build.log","kernel.log","result.json"):
        path = OUT / name
        if path.is_file():
            data = path.read_bytes()
            print(f"=== {name} sha256={sha(data)} ===")
            for line in data[-9000:].decode(errors="replace").splitlines():
                print("    " + line)
    lines = [f"{sha(p.read_bytes())}  {p.name}" for p in sorted(OUT.glob("*")) if p.is_file() and p.name != "SHA256SUMS"]
    (OUT / "SHA256SUMS").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    phase = sys.argv[1]
    try:
        if phase == "environment":
            trusted_adapter().environment()
        elif phase == "prepare":
            prepare()
        elif phase == "check":
            check()
        elif phase == "report":
            report()
        elif phase == "gate":
            require(json.loads((OUT / "result.json").read_bytes())["accepted"], "research check did not pass")
        else:
            raise ValueError("unknown phase")
    except Exception as exc:
        if phase != "gate":
            write_json("result.json", {"scope":"research_helper", "accepted":False, "phase":phase, "error":str(exc)})
        print(f"{phase}: {exc}", file=sys.stderr)
        sys.exit(1)
