# Reproducing the independent artifact checks

This directory records read-only checks of owner run `46362408453`, at commit `8afe98ba8bb11677423b6ebf3de8a5b2ab9ded1f`. The independent checks do not invoke Lean again. They authenticate the actual source, object, compiler-log, type-guard, axiom-report, and execution evidence produced by that run.

## Restore the exact manifest

The complete manifest is committed as `foundation/manifest.json.gz` to keep the evidence compact. Run the following from this directory before using `audit_batch_archive.py`:

```python
from pathlib import Path
import gzip
import hashlib

data = gzip.decompress(Path("foundation/manifest.json.gz").read_bytes())
assert hashlib.sha256(data).hexdigest() == (
    "2ae0a6a2f1c3faff9373d653b8ef078cb6508d5aedd63913979adcfc2e462f80"
)
Path("foundation/manifest.json").write_bytes(data)
```

The foundation audit independently hashed all 218 generated source files against this manifest. `foundation/cut-source-guard-map.json` binds all 215 terminal sources to their exact appended type and axiom guards. Its hash is recorded in the foundation and batch audits.

## Recheck a batch archive

Each `batches/batch-NN/audit_request_template.json` contains the public artifact metadata and the actual job's per-cut exit and timing rows. Supply a fresh authenticated artifact download URL in the request's `download_url` field, then pass that request on standard input:

```sh
python3 audit_batch_archive.py < request.json
```

Keep the temporary request outside version control. The reusable auditor reads and hashes each complete ZIP in memory. It checks the exact batch assignment, source and guarded-source fingerprints, current run and head, shared Common object identity, compiler exits, exact printed types, complete named axiom reports, and all emitted object and log fingerprints. It retains only the public receipt, small compiler logs, and an independent audit JSON. It does not retain a ZIP, generated source bundle, compiled object, or signed download URL.

The actual ZIP digests and artifact IDs are recorded in the per-batch audits. A missing, mismatched, truncated, or disallowed report fails the audit. This evidence does not itself run a new kernel check or substitute for the final all-cuts assembly.

## Reconstruct outer module scope

`reconstruct_source_scope.py` takes the repaired abstract source as its sole argument and requires its exact SHA-256 `b3e60a2b09b537e2814a3126c3f7bae5969143bff82ba812d213b88c25c4246b`. The immutable source and generator references are recorded in `source_manifest.json` and `REVIEW.json`.

The script independently reconstructs Common, Pilot, and Main source identities, checks the 431-state outer dependency graph and 215-cut coverage, and distinguishes the pilot's 214 explicit remaining hypotheses from Main's 215 unconditional cut references. Matching a generated Main source hash establishes its identity and intended coverage; actual completed execution and the final exact-target guard establish whether the complete certificate passed.

## Proof publication remains separate

These are modular kernel-certificate checks. The ordinary repository proof checker has a separate one-file import and submission policy. A complete modular certificate still needs a conforming publication route and its own unchanged official checker acceptance before it can be treated as a normal merged proof of the registered H1.
