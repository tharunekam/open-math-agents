# Exact ConicCap and FanCap verifier profile

## Scope and reviewed baseline

The final profile contains exactly thirteen modules. It supersedes the unpublished twelve-module Cap-only proposal; that twelve-module request is now rejected as incomplete. Root applied the narrow verifier edit, and the actual preparation-path review below verifies the final checker. This review did not edit the checker, workflow, geometry preparation script, active request, or proof sources.

Reviewed local baseline hashes:

| File | SHA-256 |
|---|---|
| Accepted checker baseline | `cc028668dd577c63577145a2b845ada7f9d2a847dd32418ed2c0b10b91586b1b` |
| Final thirteen-module checker | `3a840eb85cf9e5122f9b6f5a7958affab88ccc4a2a92050a0a32b80544d9bf2e` |
| `.github/workflows/w08-helper-check.yml` | `f9cc4f9f2f8ef6afea80aa8eb343cdc983412911d2b72e4a3daee660f65cadf4` |
| `hosted/prepare_geometry.py` | `9a76fa13f9975fdb04ca34399adf8fac5e73f14e6a872a92a065049b12f6be2c` |

The proposed profile authorizes exactly thirteen named modules with exact ordered local-import lists. It requires `geometry_dependencies: true` and `counting_dependencies: false`. It does not add a general thirteen-module geometry allowance or a new request flag.

## Exact graph

One valid request order is the table order below. Other topological orders are acceptable under the existing classifier, but each module's local-import list must match exactly.

| Stage | Module | Exact local imports |
|---|---|---|
| Foundations | `W08ConicOrder` | `[]` |
| Foundations | `W08SevenOrder` | `[]` |
| Foundations | `W08ConicSeven` | `[W08ConicOrder, W08SevenOrder]` |
| Foundations | `W08ConicScale` | `[W08ConicOrder]` |
| Foundations | `W08ConicSelection` | `[]` |
| Foundations | `W08ConicNineteenSelection` | `[W08ConicSelection]` |
| Foundations | `W08OrderedParameters` | `[]` |
| Geometry | `W08HyperbolaSupport` | `[]` |
| Geometry | `W08ConicRadius` | `[W08HyperbolaSupport]` |
| Geometry | `W08ConicNormalization` | `[W08HyperbolaSupport]` |
| Geometry | `W08ConicTransfer` | `[W08ConicRadius, W08ConicNormalization]` |
| Geometry | `W08ConicCap` | `[W08ConicTransfer, W08ConicScale, W08ConicSeven, W08ConicNineteenSelection, W08OrderedParameters]` |
| Geometry | `W08ConicFanCap` | `[W08ConicCap]` |

The actual local imports in all thirteen current proof files were read and matched this map exactly. Their current source commands request 122 reports: 51 foundation reports and 71 geometric reports. Source and report-list hashes still belong in the concrete reviewed request; the graph alone does not authorize alternative bytes.

## Minimal code delta

Add this fixed constant near the existing profile constants:

```python
CONIC_CAP_IMPORTS = {
    "W08ConicOrder": [],
    "W08SevenOrder": [],
    "W08ConicSeven": ["W08ConicOrder", "W08SevenOrder"],
    "W08ConicScale": ["W08ConicOrder"],
    "W08ConicSelection": [],
    "W08ConicNineteenSelection": ["W08ConicSelection"],
    "W08OrderedParameters": [],
    "W08HyperbolaSupport": [],
    "W08ConicRadius": ["W08HyperbolaSupport"],
    "W08ConicNormalization": ["W08HyperbolaSupport"],
    "W08ConicTransfer": ["W08ConicRadius", "W08ConicNormalization"],
    "W08ConicCap": [
        "W08ConicTransfer", "W08ConicScale", "W08ConicSeven",
        "W08ConicNineteenSelection", "W08OrderedParameters",
    ],
    "W08ConicFanCap": ["W08ConicCap"],
}
```

Add `"W08ConicCap"` and `"W08ConicFanCap"` to the fixed `GEOMETRY_MODULES` set. This ensures a standalone or underdeclared request for either module cannot be treated as Mathlib-only because its import metadata is absent. Their ordinary dependency propagation also reaches geometry, but that propagation is not the sole protection.

Immediately before the existing bounded-count check in `prepare()`, compute:

```python
conic_cap = (
    geometry and not counting
    and {module["name"] for module in request["modules"]}
        == set(CONIC_CAP_IMPORTS)
)
maximum = 13 if conic_cap else (12 if counting else (7 if geometry else 3))
```

Keep the existing `1 <= len(...) <= maximum` requirement. Duplicate modules remain independently rejected by the existing per-module and stage checks; a duplicate cannot extend the profile's thirteen-entry ceiling.

In the existing `if geometry:` graph-validation block, retain the counting case first, then add one branch before the present conic-radius case:

```python
elif conic_cap:
    require(
        {module["name"]: module.get("imports", []) for module in records}
        == CONIC_CAP_IMPORTS,
        "unexpected conic-cap local import graph",
    )
```

All subsequent conic-radius and legacy geometry branches remain unchanged. In particular:

- Existing Mathlib-only requests retain the three-module ceiling.
- Existing general geometry requests retain the seven-module ceiling.
- Existing counting requests retain their exact required/optional name sets and twelve-module ceiling.
- Existing two-, three-, and four-module conic-radius profiles remain available.
- A counting-enabled Cap request reaches the original counting graph check and fails; the Cap profile never enables the R3 reduction.

There is no need to change `prepare_geometry.py`. HyperbolaSupport still needs only the two existing byte-pinned geometric reductions. The existing two geometric helper probes remain mandatory, and the counting flag remains false.

## Runtime and evidence behavior retained

The proposed edit changes graph authorization and the fixed classification of two new modules. It leaves the source-path restrictions, source/assembled hashes, forbidden-token scan, required report commands, compiler and dependency pins, and actual dependency-report checks intact.

The existing staged execution has the required behavior for this graph:

1. Seven foundations compile in request-relative topological order. A failed dependency blocks its consumer, while independent modules still leave their own evidence.
2. Geometry setup begins only after the entire foundation stage passes.
3. `check_geometry` revalidates every foundation record, source, `.olean`, log, report map, and environment binding before reuse.
4. Six geometric modules compile with dependency blocking. Cap consumes only accepted exact dependencies from this same run.
5. Finalization requires the exact complete sequence of foundation and geometry records, both accepted stage manifests, actual pinned geometry provenance, and all requested successful reports.

The 300-second per-module timeout, process-group cleanup, fresh-output requirement, three allowed axioms, workflow step limits, and job limit remain unchanged. No existing successful evidence is accepted merely because a module has passed in an earlier run.

## Actual preparation-path validation

The final checker at SHA256 `3a840eb85cf9e5122f9b6f5a7958affab88ccc4a2a92050a0a32b80544d9bf2e` was tested by calling its actual `prepare()` function, with fresh temporary source, request, and output fixtures. Only `git_head` was mocked to provide explicit fixture checkout identity. Source reading, byte hashing, guard assembly, import topology, exact graph authorization, Boolean checks, report-command checks, scanner gates, and prepared-record writing all ran through the actual checker code.

The initial authorization-suite request was SHA256 `047977608efc84ca9c649d7ce26d2d4dc39c9dbddd5e36a9e2d738b7b06292e3`. Its thirteen real source files, all ordered local imports, and all 122 literal report commands were verified against the request. The resulting stages were seven foundations and six geometric modules.

The initial review record had SHA256 `601b6d8aa3f965b430ce09a9411dc9831d90a795f205326ea8f77b3eb14659ae`. Its preserved authorization suite contains **53 cases, 71 actual preparation invocations, 15 accepted cases, and 38 required rejections**. Thirteen historical positive profiles and five legacy boundary cases were each executed against both the accepted baseline and the final checker.

After the diagnosis-driven OrderedParameters image-membership repair, one exact current preparation case was refreshed. The final request SHA256 is `3ba19bacbe31263a823b3e3378456d0cae4ae12259515682f43dc396de87274c`; the sole changed source is OrderedParameters at `7b22fd6fcbd8c1e51c5595df81eec1af9d23089e6e545a1355ef6691797a208b`. The current [conic-cap-profile-review.json](conic-cap-profile-review.json) has SHA256 `141742ce7e7ce067b5dc4e4e6f79394ecf2aac8873eb9e6550fab9bf14fd116c`. It retains the complete initial suite and explicitly adds the single successful refresh, for 54 cases and 72 preparation invocations in total. All thirteen sources, ordered imports, 122 report commands, and seven/six stage counts were rebound to the repaired request; the unchanged authorization suite was not repeated.

The historical cases use the actual downloaded proof bytes and original source/guard hashes. They cover the pinned CollisionBudget source with its separately assembled guard, independent and locally dependent three-foundation batches, four- and seven-module geometry batches, eleven- and twelve-module counting batches, and the two-, three-, and four-module conic-radius profiles.

The required rejections include all fifteen cases from the initial proposal, the now-incomplete twelve-module Cap-only graph, missing or incorrect FanCap dependencies, standalone Cap/FanCap requests, mismatching source and assembled hashes, changed source bytes, a missing required command despite matching hashes, duplicate or empty expected declarations, non-Boolean flags, forward or duplicate modules, and the unchanged legacy module-count bounds.

Duplicate actual report lines remain subject to the existing runtime `parse_axioms` uniqueness check. A separate direct call to that unchanged parser rejected two identical synthetic report lines. Preparation checks command presence and uniqueness of the requested declaration list; it does not substitute for the later actual-report check.

AST comparison found that `prepare()` is the only function body changed from the accepted baseline. All runtime and evidence-validation function bodies are identical. The checker, workflow, geometry preparation script, and active request were hashed before and after the tests and remained unchanged. No Lean process or dependency setup was invoked. Only the test's own temporary fixture trees were removed.

## Publication boundary

The verifier profile is ready for root's independent delta and review-record inspection. A later diagnosis-driven proof repair should refresh the exact current thirteen-module preparation case and source bindings; it does not require repeating unchanged profile authorization tests. Actual hosted compilation and all source/output/report/environment validations remain mandatory for the final proof graph.
