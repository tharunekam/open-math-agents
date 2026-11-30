"""Run the frozen owner-repository verifier against this worker's exact Git proof."""
import hashlib
import importlib.util
import os
import sys
from pathlib import Path

OWNER = "tharunekam/open-math-agents"
BRANCH = "refs/heads/research/math-fleet/w01"
TARGET = "Erdos386.erdos_386.variants.forall.R1.H1"
PROOF_PATH = f"proofs/{TARGET}.lean"
VERIFIER_COMMIT = "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8"
REDUCTION_BLOB = "f2d927ee05b287659bb3b02ce45a606f44dba3e2"
WORKFLOW_PATH = ".github/workflows/math-fleet-w01-erdos386-forall-verify.yml"
DRIVER_PATH = "research/math-fleet/workers/w01/verify_erdos386_forall.py"


def load_verifier():
    root = Path(os.environ["GITHUB_WORKSPACE"])
    source = root / "control/research/math-fleet/verifier/verify.py"
    spec = importlib.util.spec_from_file_location("frozen_verifier", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.head(module.CONTROL, VERIFIER_COMMIT)
    # The owner fork contains the identical checker commit and blobs.
    module.PINS["checker_repository"] = OWNER
    return module


def prepare(verifier):
    verifier.require(os.environ.get("GITHUB_REPOSITORY") == OWNER, "wrong repository")
    verifier.require(os.environ.get("GITHUB_REF") == BRANCH, "wrong branch")
    verifier.require(os.environ.get("GITHUB_EVENT_NAME") == "push", "wrong event")
    commit = os.environ["GITHUB_SHA"]
    verifier.head(verifier.SOURCE, commit)
    proof = verifier.git(verifier.SOURCE, "show", f"HEAD:{PROOF_PATH}").stdout
    parent_path = "reductions/Erdos386.erdos_386.variants.forall.R1.lean"
    parent = verifier.git(verifier.CHECKER, "rev-parse", f"HEAD:{parent_path}")
    verifier.require(parent.stdout.decode().strip() == REDUCTION_BLOB, "parent reduction changed")
    request = {
        **verifier.PINS,
        "schema_version": 1,
        "purpose": "proof_verification",
        "request_id": "w01-erdos386-forall-" + commit,
        "target_id": TARGET,
        "source_repository": OWNER,
        "source_commit": commit,
        "proof_path": PROOF_PATH,
        "proof_git_blob": verifier.blob_id(proof),
        "proof_sha256": verifier.digest(proof),
    }
    verifier.write_json("request.json", request)
    verified_request = verifier.request()
    verifier.write_json("validation.json", {
        "status": "validated",
        "verification_key": verifier.verification_key(verified_request),
        "request_sha256": verifier.digest((verifier.OUT / "request.json").read_bytes()),
        "parent_reduction_git_blob": REDUCTION_BLOB,
        "upstream_verifier_commit_in_owner_repository": VERIFIER_COMMIT,
        "owner_driver_sha256": verifier.digest((verifier.SOURCE / DRIVER_PATH).read_bytes()),
        "owner_workflow_sha256": verifier.digest((verifier.SOURCE / WORKFLOW_PATH).read_bytes()),
    })
    verifier.prepare()


def report(verifier):
    # Print the real compiler diagnostics so revisions need not wait for an artifact download.
    for name in ("result.json", "adapter-error.json", "lint.json", "verdict.json",
                 "build.log", "proof.log", "guard.lean", "axioms.json"):
        path = verifier.OUT / name
        if path.is_file():
            data = path.read_bytes()
            print(f"=== {name}  sha256={hashlib.sha256(data).hexdigest()} ===")
            for line in data[-16000:].decode(errors="replace").splitlines():
                print("    " + line)


def main():
    verifier = load_verifier()
    command = sys.argv[1]
    if command == "prepare":
        try:
            prepare(verifier)
        except Exception as error:
            verifier.write_json("adapter-error.json", {"phase": "prepare", "error": str(error)})
            raise
        return 0
    if command == "report":
        report(verifier)
        return 0
    return verifier.main()


if __name__ == "__main__":
    sys.exit(main())
