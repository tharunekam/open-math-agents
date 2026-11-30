# Hosted checks for the W08 research helpers

The branch-specific `w08-helper-check` workflow compiles the exact modules listed
in `request.json`. It is a helper verifier, separate from the catalogue checker.
The first request contained the original collision-budget source plus explicit
guards, the actual coefficient-12 `tri_bound` replacement, and the four-face
multiplicity classification and indexed-sum identity.

## Current verified results

The following entries cover twenty-eight distinct helper module files and 262
requested declaration reports. Every successful entry was reconciled against
the downloaded artifact, exact request and source bytes, actual log reports,
compiled outputs, and pinned runtime. The allowed axiom set is unchanged.

| Checked result | Modules / reports | Exact run and evidence |
| --- | ---: | --- |
| Complete original geometric/counting chain, including the single-coloring aggregate and the conditional excess bound 32742 | 12 / 104 | [run 46372247336](https://github.com/tharunekam/open-math-agents/actions/runs/46372247336), [receipt](evidence/46372247336/RECEIPT.json) |
| Nineteen-parameter saturation, row obstruction, and their explicit conditional composition | 3 / 33 | [run 46370507797](https://github.com/tharunekam/open-math-agents/actions/runs/46370507797), [receipt](evidence/46370507797/RECEIPT.json) |
| Seven-label finite certificate, exhibiting five ordered labels and all ten distinct triple values | 1 / 6 | [run 46373611706](https://github.com/tharunekam/open-math-agents/actions/runs/46373611706), [receipt](evidence/46373611706/RECEIPT.json) |
| Conditional thirty-apex arithmetic bound, with its exact hypotheses and scalar witness | 1 / 8 | The same run and receipt; these two independent modules passed although ConicOrder failed |
| Actual normalized circumradius formula and affine-isometry normalization of the original conic | 2 / 29 | [run 46376227309](https://github.com/tharunekam/open-math-agents/actions/runs/46376227309), [receipt](evidence/46376227309/RECEIPT.json); its unchanged hyperbola dependency also passed five reports already counted above |
| Exact scalar order/crossing identities and their seven-parameter composition, exhibiting five labels with ten distinct Phi values | 2 / 20 | [run 46376497634](https://github.com/tharunekam/open-math-agents/actions/runs/46376497634), [receipt](evidence/46376497634/RECEIPT.json); SevenOrder also recompiled with the same output hash and six reports already counted above |

| Exact actual-radius/Phi scale identity and positive direct-or-reciprocal seven-parameter selection | 2 / 16 | [run 46382232266](https://github.com/tharunekam/open-math-agents/actions/runs/46382232266), [receipt](evidence/46382232266/RECEIPT.json); unchanged ConicOrder recompiled with its previous output hash and twelve reports already counted above |

| Original circle/radius transport and canonical parameterization under an affine isometry | 1 / 16 | [run 46384107500](https://github.com/tharunekam/open-math-agents/actions/runs/46384107500), [receipt](evidence/46384107500/RECEIPT.json); its three accepted dependencies recompiled with 34 reports already counted above |
| Seven usable parameters selected from nineteen signed parameters, including the antipodal boundary | 1 / 6 | [run 46384340767](https://github.com/tharunekam/open-math-agents/actions/runs/46384340767), [receipt](evidence/46384340767/RECEIPT.json); Selection also passed, but the independent ordered enumeration failed and the batch remained failed |

| Complete finite ordering, actual nineteen-point conic theorem, and original fan-support/incidence caps | 3 / 24 | [run 46388512675](https://github.com/tharunekam/open-math-agents/actions/runs/46388512675), [receipt](evidence/46388512675/RECEIPT.json); all thirteen integrated modules passed 122 reports, with unchanged dependencies already counted above |

The original dependency probes are additional to those 262 helper reports.
Source inspection, symbolic checks, and independent
mathematical review do not replace an actual successful kernel invocation.

The remaining two-dense-radius geometric core and the parent theorem are open.
These helper results are not catalogue acceptances or new target closures.
The scope and exact remaining hypotheses are recorded in
[`W08TwoDenseCore-notes.md`](../W08TwoDenseCore-notes.md).

## Repository and runtime scope

All mathematical inputs come from `tharunekam/open-math-agents`. The original
W08 arithmetic file is pinned to `9022c04362ddea54f83818720ab39cf3251986c7`;
new sources and guards come from the exact triggering review commit. Every
source, guard, and assembled module has a required SHA256 in the request.

The job has only `contents: read`, persists no checkout credentials, and does
not run a publication action. It leaves worker branches, CONTROL, the official
checker, and the existing w10 request untouched. Public compiler/library
dependencies are read-only inputs: Lean 4.33.1, formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

The isolated hosted job shares the fleet verifier's serial concurrency group.
Setup and compilation use the runtime lock. A default-branch trusted cache may
be restored before other runtime processes start; no cache is saved by this job.
Setup is bounded, each module has a five-minute process timeout, and the complete
job has a 115-minute bound with time reserved for failure evidence. The Mathlib-only
foundation phase has a twenty-six-minute bound. Only after it passes does the
optional geometry setup run, with its separate twenty-minute bound, followed by
the thirty-seven-minute geometric helper phase. The aggregate graph contains at
most twelve five-minute module processes across the two phases.
Timeouts terminate the entire compiler process group before evidence is finalized.


## Exact conic-cap integration profile

The separate conic-cap profile permits exactly thirteen named modules and their
exact ordered local imports, as recorded in `CONIC_CAP_IMPORTS`. Seven are
Mathlib foundations and six are geometry modules. It includes the actual
nineteen-point conic theorem and the original fan-incidence consequence in one
same-run check, with 122 requested reports. It requires geometry setup and
forbids the counting flag. No other geometry graph receives this thirteen-module
ceiling; the existing foundation, geometry, counting, and radius/transfer
profiles keep their prior name sets and bounds.

The only verifier changes from accepted SHA256
`cc028668dd577c63577145a2b845ada7f9d2a847dd32418ed2c0b10b91586b1b`
are the fixed exact import map, fixed geometry classification of Cap and FanCap,
and the exact-profile count/graph branch. Removing those additions reproduces
the accepted verifier byte for byte. Actual `prepare()` fixture checks are
recorded in `conic-cap-profile-review.json`, with their checkout-identity mock
explicitly disclosed. All source, assembled hash, report, runtime, dependency,
axiom, fresh-output, phase, and final-result checks remain in force. The workflow
and geometric dependency preparation are unchanged.

## What constitutes a result

`helper-evidence/RESULT.json` identifies the exact review commit, source bytes,
actual compiler/dependency revisions, module exit codes, and declaration-specific
axiom reports. Every expected declaration must have exactly one report using
only `propext`, `Classical.choice`, or `Quot.sound`. Missing evidence, changed
source bytes, timeout, compiler failure, or an unexpected axiom cannot pass.

A successful status is `kernel_checked` for the named conditional helper
statements. `official_checked`, `catalog_obligation_closed`, and `new_submission`
remain false. The workflow never claims independent compilation; independent
mathematical/source review is recorded separately in the proof notes.

Dependent helper modules are checked in request order within their phase. Each successful source
is compiled to a fresh `.olean` in the isolated evidence directory; later modules
may import it only after its compiler exit and complete axiom audit pass. A failed
dependency blocks its consumers. These outputs never enter the shared cache.
Proofs already checked successfully are omitted from later requests unless their
compiled module is actually required by a new proof.
Before geometric compilation reuses the foundation outputs, the verifier checks
their request/run/environment binding and exact source, compiled-output, log,
and axiom evidence again. Fresh compilation rejects an existing output file.
Failed foundations preserve successful independent checks and stop the geometric
build. The final gate requires the exact complete module set and both applicable
phase records; a partial phase cannot produce a successful overall result.

When `geometry_dependencies` is true, the request must contain the four modules
in the closure/aggregation/geometry graph, optionally extended by the named
parallelogram, fan-multiplicity, and enhanced-budget modules. `prepare_geometry.py` copies
only the two explicitly pinned reduction files from this repository into the
isolated dependency checkout. It checks the Git tree entries and exact bytes,
builds the generated geometry module under an exclusive runtime lock, and probes
the actual axioms of `Erdos827Fan.complete_block` and
`Erdos827Fan.radius_coloring`. Both reports must use only the allowed axioms.
The helper check and final result require that preparation to finish with status
`built`; a missing or failed geometry record cannot pass. This setup does not run
the catalogue checker, submit a target, or modify a remote dependency repository.

The aggregate request additionally sets `counting_dependencies`. It requires the
eleven named modules connecting the original counts to one actual radius coloring,
optionally accompanied by `W08HyperbolaSupport`. The setup then copies and builds
the exact pinned original R3 reduction as its third source and probes its shadow,
chord, vertex, and dense-excess helpers. Its Git blob is
`c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3`. A geometry-only setup record cannot
satisfy an aggregate-counting request.

A separate bounded conic-geometry profile requires exactly HyperbolaSupport and
ConicRadius, optionally accompanied by ConicNormalization and then ConicTransfer.
Radius and Normalization must each declare HyperbolaSupport as their sole local
import. Transfer requires both Radius and Normalization, in that exact order;
it cannot omit the normalization module. All three names always classify as
geometry, even when malformed metadata omits their imports. Counting
setup is false for this profile. It reuses the same two pinned geometric reduction
sources, fresh same-run outputs, actual axiom checks, source/provenance binding,
timeouts, and final gate. It does not widen the existing aggregate graph.
Twenty-four targeted preparation cases checked the valid graphs, malformed
imports/dependencies/flags, source tampering, unchanged older graphs, and module
limits. These preparation checks are separate from Lean compilation.
The later Transfer-only extension passed twenty-three further preparation cases:
seven valid graphs, including the unchanged twelve-module aggregate, and sixteen
malformed requests. Removing its three local edits reproduces verifier SHA256
`367c49d418c489604ab86b1f2b0075db4a3771b73bbc96b3cee34a67d1b2b9e5` exactly.
The case outcomes are recorded in `transfer-profile-review.json`; no workflow,
timeout, dependency preparation, axiom policy, or catalogue checker changed.

Evidence and documentation changes do not trigger another compilation. The first
run's arithmetic and coefficient-12 modules passed; its multiplicity module
failed, and the exact failure is preserved under `evidence/46351355743/`.
The second and third runs also failed in multiplicity, so their aggregation and
face-closure dependents were blocked without a compiler invocation. Their exact
diagnostics and digest-verified receipts are preserved under
`evidence/46352929512/` and `evidence/46354456999/`.
The fourth run built both pinned reduction modules and passed the actual axiom
probes for the two imported geometric helpers. Its multiplicity proof had four
remaining finite universal goals, so the three local dependent modules were
blocked. The exact source hashes, geometric build/axiom logs, failed compiler
log, and digest-verified receipt are in `evidence/46355777047/`.
The fifth run passed all six enhanced-budget theorems and six expanded guards.
Multiplicity failed at an intermediate simplifier's no-progress check, so its
five dependent modules remained blocked. Its verified arithmetic module, exact
failure, geometric probes, and artifact receipt are in `evidence/46357431272/`.

The sixth attempt stopped during source preflight because a block-comment line
began with `axiom`, matching the conservative declaration scan. No compiler ran.
Its digest-verified receipt and rejection evidence are in `evidence/46361024710/`.
The seventh request changed only that comment wording in the aggregate proof.

The seventh run passed the repaired multiplicity module and all eight reports,
and again passed the arithmetic and coefficient-12 modules. It exposed finite-set
transport errors in the aggregation guards and face-closure proof. The foundation
gate preserved all three successes and stopped geometry setup as designed. Exact
logs, compiled-output hashes, and the verified receipt are in `evidence/46361402765/`.

The eighth run passed the repaired face-closure module and all five reports,
alongside multiplicity, arithmetic, and coefficient-12. Aggregation still failed
in two expanded guards because the explicit membership terms synthesized different
decidability instances. The actual diagnostics and all four successful compiled
outputs were verified; the receipt and selected evidence are in `evidence/46362655913/`.
Geometry setup remained blocked by the failed foundation gate.

The ninth request retains the twelve-module graph and adds the reviewed
apex-sum-38 hyperbola refinement, its 29/7 disjunction, the weighted arithmetic
bound, and the single-coloring geometric composition. It expects 104 actual
declaration reports. The hyperbola module now precedes its aggregate consumer.
At submission these additions were uncompiled; module-specific results and
previously checked source hashes remain separately identified.

The ninth run passed all five foundations and the parallelogram module: six
successful modules with 51 actual declaration reports. This includes all 18
reports for the stronger arithmetic source. It also built all three pinned
geometric/counting dependencies and passed their six axiom probes. Geometry,
counting, dense-pair, and hyperbola support modules failed at their reported
guard transports or the missing planar-notation scope; fan and aggregate
consumers were blocked. The counting guard also needed its natural subtraction
explicitly grouped inside each summand to match the unchanged original theorem.
The tenth request repairs these four sources. All exact logs, the full new
dependency build log, successful output hashes, and verified artifact receipt
are in `evidence/46364471596/`.

The tenth geometric request is pinned to commit
`6e80bb367f785c434fd82397cdaf9049ecad1427`, run `46367722865`. Its exact
twelve-module request remains available in that commit even while subsequent
independent requests use this branch. At preparation of the eleventh request,
its foundation phase had passed and geometric dependencies were building;
no final result is inferred from that intermediate status.

The eleventh request is the independent three-module Mathlib-only conic batch
preserved as `conic-algebra-request.json`. It contains `W08ConicRows`,
`W08NineteenSaturation`, and their composition `W08ConicObstruction`, in that
order, with 33 expected reports. Both dependency-setup flags are false. It uses
the existing three-module foundation limit without any checker or workflow
change. Its final geometric phase explicitly revalidates the foundations and
records an empty geometric module set. All three sources remain uncompiled
until the actual run evidence is reconciled. Their conclusions are conditional
helpers; the parameter normalization and original geometric realization remain
separate obligations.

The completed tenth run passed ten modules and all 80 of their requested
declaration reports, plus the six original dependency probes. In particular,
all four repairs passed at their exact recorded source hashes. Only the fan
module failed, at one expanded-filter transport; the aggregate consumer was
blocked. The source/output/log hashes, complete result, dependency build, and
verified artifact receipt are preserved in `evidence/46367722865/`.

The eleventh run reached both new algebra modules. Rows failed at finite-sum
normalization and polynomial coefficients; NineteenSaturation failed at a
filtered-card rewrite and a reserved local identifier. The composition was
blocked, and no source from that run is yet kernel accepted. Its exact logs,
request-bound result, environment, and receipt are in `evidence/46368537829/`.

The twelfth request restores the twelve-module geometric graph and changes only
the fan source to repair the actual filter-transport failure. Its mathematical
prefix, guard specifications, and nine report commands are unchanged. No verifier
or workflow changes are included in this retry. The algebra batch remains
separately preserved in `conic-algebra-request.json` and its triggering commit.

The twelfth geometric retry is pinned to commit
`1a3abc504923c4884e9f8394c4ff32aa4b06c863`, run `46369737738`.
The thirteenth request independently retries the three-module algebra graph,
changing only the two sources implicated by the eleventh run's diagnostics.
The row repair controls the sum and polynomial simplifications. The saturation
repair explicitly expands the filtered-product count and renames the reserved
identifier. All theorem statements, guards, and 33 report commands are retained;
the composition source is unchanged. No checker or workflow change is part of
this algebra retry.

The twelfth run passed all eleven aggregate dependencies and their 89 requested
reports. The fan guard repair passed. Aggregate reached its first compiler
invocation and failed at seven remaining filter-decision transports; its
arithmetic and geometric specifications were not changed. The complete result,
new fan output hash, exact logs, dependency build, and verified receipt are in
`evidence/46369737738/`.

The thirteenth run is fully green at commit
`a1a94fb238894fbb76ead73fcea8703bec8f8f09`, run `46370507797`: all three algebra
modules and all 33 reports passed. Every source/output/log hash and actual report
map was read back and verified. Its empty geometry phase also passed the final
gate. The complete result and verified receipt are in `evidence/46370507797/`.
This proves the exact conditional nineteen-point parameter obstruction, not a
geometric normalization or a catalogue conjecture.

The fourteenth request restores the twelve-module geometric graph with only the
aggregate source repaired. All seven edits apply the already checked explicit
decision-instance transport; public statements, numerical coefficients, and all
15 aggregate reports remain unchanged. The verifier and workflow are unchanged.

The fourteenth aggregate retry is pinned to commit
`5c2b236795c94bc74baff11b1ba4efcecc44a7cd`, run `46372247336`.
The fifteenth request uses the separate conic-geometry profile, preserved in
`conic-geometry-request.json`, with 34 expected reports. It checks the actual
normalized radius/center formulas and the affine-isometry normalization of the
original fan conic. The normalization derives the nonzero product constant from
five general-position points; full-configuration coverage is an explicit premise.
These two new sources are not yet kernel accepted at submission.

The only verifier change is acceptance/classification of the exact two- or
three-module conic profile. Removing its two constants, two fixed stage names,
and exact import-map branch reproduces verifier SHA256
`a00446cae71f8ba3e315e6e4c6f784464bdbdced53272983b43653330ff7168f` byte for byte.
The workflow and geometric dependency preparation are unchanged.

The fifteenth geometric request is pinned to commit
`ed9ac32c89aacfea82496e79fef6c7b0be78b604`, run `46372529528`.
The sixteenth request independently checks three Mathlib-only modules with
26 reports: ConicOrder's exact rational monotonicity/crossing identities,
ThirtyApexBudget's explicitly conditional arithmetic bound, and SevenOrder's
finite order certificate. The complete request is preserved separately in
`conic-order-request.json`. Both dependency-setup flags are false.

SevenOrder is generated deterministically from the same-repository checkpoint's
exact 42-node JSON certificate. Its 169 leaves contain ordinary explicit chains
of equalities and strict inequalities, ending in irreflexivity; the generator is
not a trusted proof oracle. The full five-label conclusion includes all ten
distinct triple values. The exact generator, certificate, independent source
audit, mathematical provenance, and remaining geometric interface are documented
in the module's notes. At submission all three new modules remain uncompiled.
This request changes no verifier, workflow, runtime limit, or dependency pin.

The fourteenth run is fully green at its exact commit: all twelve modules and
all 104 requested reports passed, together with six original dependency probes.
The downloaded artifact was independently reconciled to the exact request,
source, log, output, environment, and stage records. The aggregate theorem's
source is `0360f2823b61e93974fec7dae789ee14d2e24372237e1710c2a20508de193a88`;
its new output is `01738579cad7f5df6472e1026c98d17f7d9f3d31679da8a8544ab77656e487ea`.
The verified receipt and selected evidence are in `evidence/46372247336/`.
This accepts the conditional geometric/counting helper chain and its 32742
excess bound; it does not close the remaining geometric core or parent target.

The fifteenth run passed the unchanged hyperbola dependency but rejected both
new geometric sources. The complete radius log includes local variable-scope
errors in the center calculation as well as missing planar notation in four
guards. Normalization failed in two coordinate rewrites after finite case
analysis. Error recovery introduced forbidden axioms in dependent reports, so
neither new module is accepted from that run. Exact full logs, source-bound
result, dependency evidence, and receipt are in `evidence/46372529528/`.

The sixteenth request is pinned to commit
`7547086510234841446f69ef8f507206fd49a025`, run `46373611706`.
The seventeenth request retries only the three-module conic-geometry profile,
repairing the actual radius and normalization errors. The 34 report commands,
mathematical statements, verifier, workflow, and dependency pins are unchanged.

The separately preserved `W08ConicSeven` source composes the scalar identities
with the finite seven-label certificate and exhibits an actual five-label set
with all ten explicit Phi values distinct. It remains uncompiled until its own
exact dependency graph is checked. `W08TwoDenseCore-notes.md` records two exact
37-point general-position examples showing that two dense radius families can
coexist locally; it also verifies their failure to satisfy the global core
premises. Those examples refute local shortcuts, not the remaining target.

The sixteenth run passed `W08SevenOrder` and `W08ThirtyApexBudget`: their
fourteen actual reports and fresh compiled outputs were independently verified
against the exact downloaded source, request, logs, environment, and stage
records. SevenOrder's complete finite proof checked in 15.355 seconds. The
scalar-order module failed at four local proof sites, so the batch as a whole
remained failed. Evidence and receipt are in `evidence/46373611706/`.

The seventeenth geometric retry is pinned to commit
`9634482c61469a5362afb4281e44de7ecf6d71a0`, run `46376227309`.
The eighteenth request uses the separate three-module Mathlib-only graph
preserved as `conic-seven-request.json`: repaired ConicOrder, unchanged checked
SevenOrder, and their new ConicSeven composition. It expects 26 reports. The
Order repair addresses only the actual antisymmetry and multiplication-lemma
diagnostics; all statements, guards, and report commands remain unchanged.
The new composition still requires its first actual kernel acceptance. No
verifier, workflow, runtime limit, or dependency-pin change is included.

The seventeenth run is fully green: all three conic-geometry modules and all
34 reports passed, with two additional original dependency probes. Exact source,
log, fresh output, report maps, request/run bindings, and dependency records were
independently reconciled; the receipt is in `evidence/46376227309/`. This accepts
the actual normalized radius formula and the original conic's Euclidean-isometry
normalization at their repaired source hashes.

The eighteenth run is fully green at commit
`8e69424b810b2ce7356790912765a642ab670932`, run `46376497634`. All three modules
and all 26 reports passed. ConicSeven exhibits the five-element subset and all
ten explicit Phi values from only positivity, strict ordering, and the
four-product threshold. SevenOrder's fresh output matches its previous successful
output byte for byte. The verified receipt is in `evidence/46376497634/`.

The nineteenth request checks the exact four-module conic-transfer graph, saved
as `conic-transfer-request.json`, with 50 expected reports. Transfer preserves
the original circle predicate, actual radii under an affine isometry, canonical
nonzero/injective finite parameters, and a supplied geometric coloring. Its
whole-configuration wrapper keeps the fan-cover hypothesis explicit. The three
dependencies are unchanged accepted sources; the adapter remains uncompiled at
submission. Only the narrowly reviewed helper-profile extension above is needed.

The nineteenth request is pinned to commit
`23cf290d075900b707267a3a2ca66c255e0cb8af`, run `46380077252`.
The twentieth request checks three Mathlib-only modules with 28 reports:
unchanged accepted ConicOrder, the new exact radius/Phi scale identity, and
the new direct-or-reciprocal seven-parameter selection. It is preserved as
`conic-selection-request.json`. Both new modules remain uncompiled at submission;
this request changes no verifier, workflow, or dependency pin.

The independent ordinary endpoint investigation is recorded in
`../W08SaturatedFans-notes.md`. At the hypothetical K=61 endpoint it derives
the small packing slack and hence at least 47 full fans, forcing two full fans
at one apex. It does not exclude that endpoint or settle larger K. The two
exact classification programs from the same-repository checkpoint were each
replayed once with matching source Git blobs and bounded resources. Both
completed successfully; exact sources, logs, and results are preserved in
`classification-replay-7ba7373/`. These are ordinary exact Python replays,
separate from the Lean results and their trust boundary.


The nineteenth run passed all three dependencies but rejected Transfer at two
occurrences of the nonexistent namespaced constant `Finset.insert`. The full
log and source-bound failure evidence are in `evidence/46380077252/`. The current
repair replaces only those two function arguments with the explicitly typed
insertion lambda; every statement, guard, and report command is unchanged.
The twenty-first request retries that exact four-module graph with 50 reports.
It changes no verifier, workflow, runtime limit, or dependency pin.

The twentieth run is fully green at commit
`adae57d93d3ade29966cfa28c8b52bbde7b6b58f`, run `46382232266`.
All three modules and 28 reports passed. The exact request, source, complete
log reports, fresh compiled outputs, environment, and phase records were
independently reconciled to the downloaded artifact; the receipt is in
`evidence/46382232266/`. This accepts Scale and Selection at their submitted
hashes. It does not yet accept the nineteen-parameter adapter or the final
original-geometry conic cap, which still require their own complete checks.


The twenty-first transfer retry is pinned to commit
`67c3100541795525094ce286b7a824619a1e532a`, run `46384107500`.
The twenty-second request is the separate three-module Mathlib-only graph
preserved as `conic-nineteen-request.json`, with 17 reports: unchanged accepted
Selection, the nineteen-signed-parameter selector, and the exact finite
parameter enumeration in nondecreasing squared magnitude. The latter keeps
both antipodal values; the selection proof handles that boundary explicitly.
Both new modules remain uncompiled at submission. No verifier, workflow,
runtime limit, or dependency pin is changed by this request.

The SaturatedFans notes now also retain the independently reviewed off-apex
triangle constraint T >= 10 at K=61 and a repeated-full-radius consequence
under the narrower F=0 assumption. Their scope remains ordinary mathematics,
and neither is asserted as a contradiction or a Lean theorem.


The twenty-first run is fully green at commit
`67c3100541795525094ce286b7a824619a1e532a`, run `46384107500`.
All four modules, 50 reports, and two original geometry probes passed. Transfer's
exact repaired source, complete log, fresh output, report map, and all artifact
bindings were independently reconciled; the receipt is in
`evidence/46384107500/`. Its sixteen-report acceptance preserves the original
circle predicate and actual radius under the isometry.

The twenty-second run at commit
`ff745c623189203ce5c2ea924287e5e76d33d1a4`, run `46384340767`, passed
Selection and NineteenSelection, including all six new selection reports.
OrderedParameters failed at its finite-image simplification; all three dependent
reports carried the recovery axiom and were correctly rejected. Full logs,
source-bound result, and independent receipt are in `evidence/46384340767/`.
The new selection proof is accepted at its submitted bytes, while the finite
ordering requires its targeted repair and a new complete invocation.


The twenty-third request is the exact thirteen-module conic integration graph
preserved as `conic-cap-request.json`, with 122 reports. It includes the targeted
OrderedParameters image-membership repair, the original nineteen-point conic
conclusion, and the original incidence bound I <= 14P for arbitrary finite X.
The latter two sources and the repaired ordering remain candidates at submission.
No whole-configuration conic or cover hypothesis is inferred. Every dependency
must compile freshly and pass its actual report gate in this same invocation.
The reviewed helper-profile change is described above; workflow, runtime limits,
geometric reductions, and official checker are unchanged.

The separate ordinary continuation in `../W08MixedCharge31-notes.md` improves
the mixed-five charge to 31U under the independently derived U <= 8350 bound.
Its saved rational certificate covers every one of 2699 cases and 75572 exact
dual inequalities. Root independently replayed the saved bytes, reviewed the
high-sourced graph relaxation, checked the downstream coefficient identities,
and verified the common-palette argument. The record is
`../W08MixedCharge31-review.json`. Conditional on the stated ordinary checkpoint
inputs, the K=61 endpoint now satisfies F <= 546, has at least 51 full
apex-radius pairs and at most 50 corresponding radii. A radius must therefore
be full at two distinct apices. This excludes the recorded F=684 fiber
relaxation. It neither proves that remaining geometry impossible nor settles
all K>=62, and it is not a Lean or catalogue acceptance.


The twenty-third run is fully green at exact commit
`1d60f0180082d4f2be63d159f106a06c888b8073`, run `46388512675`, job
`141746339671`. All thirteen modules, all 122 reports, and both original
geometry probes passed. The downloaded artifact was independently reconciled
against the exact request, all source bytes, complete logs and actual axiom
maps, fresh compiled outputs, runtime/dependency pins, and both stage manifests.
The receipt and selected complete evidence are in `evidence/46388512675/`.

The actual geometric result is now accepted: nineteen points in original general
position on the supplied normalized rectangular hyperbola contain five points
with ten distinct circumradii. Its contrapositive bounds that same normalized
subset by eighteen. The separately checked FanCap adapter applies the actual
supported-four-set normalization, derives at most fourteen external apices for
every four-subset, and proves I <= 14P for arbitrary finite X under the original
no-rainbow hypothesis. No whole-X cover assumption is used in this conclusion.
The repaired ordered enumeration also passed its three reports. Every unchanged
dependency produced the same compiled-output hash as its earlier accepted run.

This completes the intended conic-to-original-incidence helper chain. The
remaining arbitrary GP37 core and parent target are still unresolved. The
ordinary 31U endpoint refinement and geometric continuation are kept distinct
from this successful Lean invocation. Evidence-only updates do not change the
accepted source bytes, active request, verifier, or workflow and do not require
another compiler run.

The artifact also preserves complete compiler logs and the exact compiled
sources. A green run must still be reconciled to those exact bytes before its
result is reported or adopted. After a failed attempt, preserve its evidence and
change only the source or verifier component implicated by the actual error.

Before the first run, targeted adapter checks passed for allowed and empty axiom
sets and rejection of forbidden, missing, or duplicate reports, changed source
bytes, and absent result evidence. These checks are not Lean compilation.

## Latest ordinary geometric and shadow continuation

The separately frozen `../W08ThirdShadow-notes.md` retains the isolated-vertex
term G = F + 2Z and uses a third shadow moment. Its exact standard-library audit
checks all 32768 complementary six-graphs, the degree polynomial, local packing,
and the zero-, one-, and two-extra-triangle cases. Root independently read and
replayed the packet; the record is `../W08ThirdShadow-review.json`.

The subsequent `../W08ConicShadowBudget-notes.md` connects the fixed-parallelogram
canonical conic to the eighteen-point cap. This gives at most seven full-six
extension pairs for each parallelogram. Stronger charges for the same conic
families give B <= (32/3)x + M3 and B <= 16x + M3/2. A noncircular refinement
then limits each center to four antipodal pairs and improves the full-six count
to 3f6 <= 2x. Under the stated ordinary K=61 assumptions, the resulting bounds
are G <= 266, x <= 7, f6 <= 4, at most four partial dense classes, and at least
57 full apex-radius pairs. A radius full at two apices has at least thirteen
additional triangles avoiding both apices. The independent root review and
exact replay are in `../W08ConicShadowBudget-review.json`.

The same packet preserves an exact aggregate profile with G = 264. It satisfies
the displayed scalar and shadow moments, a multiset of six-graph types, and
37 separate local partitions. It is not a global bad-four family, coloring,
or planar counterexample. Its role is to show precisely which geometric
compatibility is still missing from those scalar constraints.

`../W08TwinFullFanCenters-notes.md` proves exact center and alternating-sum
identities, restricts common-link components, and excludes the five-, six-,
and seven-point twin-full residuals. Its eight-point integer example has
rainbow five-subsets. In contrast, `../W08NoRainbowEight-notes.md` gives an
exact eight-point configuration on xy = 1 with two full same-radius links
and no rainbow five-subset. Both are independently replayed in their adjacent
root review JSON files. The latter example rules out a blanket local
impossibility even with no-rainbow5; it does not satisfy the GP37 global counts.

These additions are ordinary proofs, finite exact audits, and carefully scoped
examples. They do not change the twenty-eight accepted Lean sources, the active
request, checker, workflow, or official catalogue status. The remaining GP37
core and parent problem are still unresolved. The checked chain and these
continuations are reviewable in draft PR #120 on an isolated branch containing
only the W08 recovery directory and its dedicated helper workflow.

### Further palette and local-geometry results

`../W08PaletteFifty-notes.md` sharpens the full-radius palette to at most 49.
Fifty globally full radii force the actual local inequality
F_a >= 16(h_a - 1), hence F >= 384 at K=61, contradicting G <= 266.
The proof handles every number of partial dense classes. A separate exact
partition optimization, independently replayed by root, checks 77 local states
and gives minima 384, 442, 500, 558, 616 for zero through four partial classes.
Its complete certificate is `palette-fifty-certificate.json`, and the review
record is `../W08PaletteFifty-review.json`.

`../W08ZeroSlackPalette-notes.md` then excludes the particular F=0, L=49 branch.
It proves the needed support restriction and forces one radius to be full at
all thirteen points of an actual support set. The proof uses Pinchasi's
published theorem on pairwise intersecting unit circles, whose precise
statement was checked against the publisher and author-institution records.
This is an explicit external ordinary input, not a new Lean acceptance.
The note and `../W08ZeroSlackPalette-review.json` retain the unresolved F>0 and
L<=48 boundaries.

The separate `../W08SmallTwinIntersection-notes.md` uses the small two-pairs
budget to permit at most one common four-cycle and at most five common
degree-two vertices. Its exact rational audit excludes eleven of twelve
pairings of five-cycles on a common five-point block. The complementary pairing
and general long-cycle configurations remain open.

`../W08OffConicLocalEight-notes.md` gives another exact scoped counterexample:
the two shared-chord completions can lie off the common-six conic while all
eight points have no rainbow five. Both apex links have only six edges on
those eight points, so this does not supply completed twin-fullness. Its
degree-six algebraic audit and independent review identify precisely why
propagation cannot follow from the eight-point restriction alone.
