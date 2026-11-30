# Reproducing the frozen verifier's offline review

This packet preserves the exact five-file deployment bundle, the author's offline evidence, the independent review, and only the fixtures read by the offline tests. No Lean installation, Mathlib cache, formal-conjectures checkout, or other large runtime is needed.

This preparation did not rerun tests or change verifier code. The existing independent run passed all 12 test functions. These are offline adapter/workflow tests; reproducing them does not establish that GitHub Actions ran Lean or accepted a new mathematical result.

## Frozen identities

- Immutable deployed source: [tharunekam/open-math-agents@2243058c75542b326cfd67bf33b2a43f4f15e32c](https://github.com/tharunekam/open-math-agents/tree/2243058c75542b326cfd67bf33b2a43f4f15e32c), deployed on `research/math-fleet/w10`. The packet includes the five matching frozen files, so reproducing the offline suite requires no source download. Their manifest entries also record exact origin URLs.
- Deployment manifest SHA256: `97ba25f246a36c226591d2430c0bba876f388eea00a4827aab961cbc2df17c9a`.
- Test source SHA256: `bc11224cc5363eea10c5f0c9da4ada497a2d1fd342952a3c027c2daa70c9f84f`.
- Existing H2 source SHA256: `92402afbb3df0f1a50a28b4c7b4722c73e0e85e556d92efd7c54a6eb4c9b3c0e`.
- Independently checked generated H2 submission SHA256: `1596a9b81183cbde2ed53edc9de1d6b9852102aa80b8ee326efcd3ff38feef65`.

The deployment manifest and original review documents contain historical absolute workspace paths. Preserve those files unchanged. For a relocated packet, use the relative paths described below; do not try to open the historical absolute paths.

## Directory layout

The suggested durable location is:

`research/math-fleet/workers/w10/reviews/20261130/verifier/`

Place this guide and `PACKET_MANIFEST.json` at that directory's root. Other entries live beneath its `workspace/` directory, preserving their original workspace-relative paths.

The layout matters: `tests/test_verifier.py` computes its bundle directory from its own filename, then finds H2 fixtures two parent directories above the bundle, under `proof-work/review-h2-20261130/`. Copying only the test file or flattening the packet will break those lookups.

| Relative to packet root | Contents and purpose |
|---|---|
| `workspace/progress/verifier-20261130/.github/workflows/math-fleet-verify.yml` | Frozen workflow; read by the workflow-structure test. |
| `workspace/progress/verifier-20261130/research/math-fleet/verifier/` | Exact `verify.py`, `lake-log.py`, `request.json`, and deployment `README.md`. |
| `workspace/progress/verifier-20261130/tests/test_verifier.py` | The unchanged 12-test suite. Its directory must be writable for temporary fixtures. |
| `workspace/progress/verifier-20261130/reference/` | Exact `check.sh`, `lint.py`, and `oma_audit.lean`; their hashes are tested. |
| `workspace/progress/verifier-20261130/` | Saved `deployment-manifest.json`, author `offline-validation.json`, and author `offline-tests.log`. |
| `workspace/proof-work/review-h2-20261130/` | The four H2 fixtures listed below. |
| `workspace/proof-work/verifier-review-20261130/` | Reviewer `REVIEW.json`, `REVIEW.md`, `offline-test-run.json`, and `offline-tests.log`. |

The four required H2 fixtures are:

1. `proofs/Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2.lean`: exact source bytes checked against the request.
2. `lint.json`: the actual checker metadata used to construct the expected guard.
3. `official-guarded-submission.lean`: the preserved, independently compiled submission used as the comparison fixture.
4. `official-lean.full.log`: the actual theorem axiom report used by the parser test.

The source and guarded submission are both retained deliberately. Reconstructing the expected fixture using the adapter being tested would remove the independent byte comparison. These fixtures total less than 184 KB; none contains a compiler or cache.

## Prerequisites and integrity check

The recorded environment used Python 3.12.14, PyYAML 6.0.3 and Git 2.56.1 on Linux. Provide Python, the `yaml` module and Git before running offline. Their installers are not included in this packet, and the test suite does not download them.

From the packet root, verify the listed files before execution:

```python
from pathlib import Path
import hashlib
import json

packet = json.loads(Path("PACKET_MANIFEST.json").read_text())
prefix = packet["github_base_path"] + "/"
for item in packet["files"]:
    path = Path(item["suggested_github_path"].removeprefix(prefix))
    data = path.read_bytes()
    assert len(data) == item["bytes"], path
    assert hashlib.sha256(data).hexdigest() == item["sha256"], path

bundle = Path("workspace/progress/verifier-20261130")
frozen = json.loads((bundle / "deployment-manifest.json").read_text())
for item in frozen["deploy_only_files"]:
    data = (bundle / item["path"]).read_bytes()
    assert len(data) == item["bytes"], item["path"]
    assert hashlib.sha256(data).hexdigest() == item["sha256"], item["path"]

print("Packet inputs and frozen deployment bundle match.")
```

This is an integrity check, not a new proof or Lean test. The packet manifest does not include its own hash because that would be self-referential; its identity should be recorded externally with the publishing commit.

## Run the existing offline suite

From the packet root:

```bash
cd workspace
PYTHONDONTWRITEBYTECODE=1 python3 -B progress/verifier-20261130/tests/test_verifier.py
```

Expected result: 12 test functions pass, ending with `OK`.

The suite creates and removes small temporary Git repositories and fake Lake executables beneath `progress/verifier-20261130/tests/`. It invokes those test fixtures, Python and Git; it does not invoke Lean, use the shared Lean runtime, download dependencies, or contact GitHub. Keep the checkout writable during the test.

Do not overwrite the preserved author or reviewer logs with a new run. Durations, timestamps and temporary paths may differ, so a new log need not match a historical log's hash. The packet hashes establish the historical input/evidence identities; the repeated test result establishes whether the unchanged offline suite passes in the new environment.

## Interpretation

The author and reviewer records are separate. Both refer to the frozen bundle, and the reviewer independently ran all 12 tests. A successful reproduction confirms the offline boundary, guard/log and workflow-structure checks covered by that suite. Hosted runner availability, actual Lean execution, source novelty and upstream acceptance require their own recorded evidence.

Publish all entries in `PACKET_MANIFEST.json` at their suggested paths. They have been checked for local availability; this packet preparation itself performs no remote writes.

