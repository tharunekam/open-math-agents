# Fourth-batch immutable intake binding review

**PASS for exact intake binding. Kernel verification remains pending for this batch.**

Repository: `tharunekam/open-math-agents`. Immutable source commit: `8eac5df8dadc0925a8fa86e806ad13ffb1b59bab`. Request SHA256: `6a016fbbdc6778d28f17c043c1fe0effea74abbfac895dadcd5ed104f028a568`.

| Helper | Source declarations | Expected paired axiom reports | Assembly SHA256 |
| --- | ---: | ---: | --- |
| leaf-history | 11 | 22 | `dec6616c8b6cf440fb8e42ca19124aadc173b254d3862b3cfc1c8f3f2d96cb34` |
| matching-damage | 7 | 14 | `506dc90250d25f1e78fd96a30cb5fe084c91a31306c85561c266e19b6f9f053b` |
| frozen-tests | 4 | 8 | `d0b942ae7bcb82734142a576bfa3099b5c75f00abba42c3bfb02fd15f385176f` |
| residual-pool | 1 | 2 | `53cd1adebf74621e8c30d1e22e306f85a4ee305c1eed2a1bf90f94b3ccfbd3f0` |

All twelve remote source, guard and declaration-map files were fetched from that immutable owner-repository commit; returned bytes and Git blobs match the local packet and request. All 105 local source-package entries match the intended publication bytes. The eight metadata-only session-path redactions reverse exactly to their recorded originals.

The leaf/history bundle uses the reviewed explicit `Set.Icc 2 n` token repair and the two proof-local `classical` removals in the original history guards. Its only assembly changes are a single retained `import Mathlib`, concatenation, and removal of standalone guard axiom-print commands. Matching damage uses the independently reviewed two-site compiler repair and unchanged literal guards. Frozen tests retain revision-2 guards, and the residual-pool source retains its reviewed exact dependencies and literal guard. All five component source, raw-guard, declaration-map and independent-review hashes are bound in the JSON report.

The request contains 23 source declarations: 21 theorems and two equivalence definitions. The reviewed adapter (`84d9656a8efb25a34647e77b24eb9132ae7826640c70201dff588b430febb83f`) validates the request and produces exactly 46 paired axiom commands. Pure assembly and policy checks pass for all four helpers. No compiler, CI rerun, extra test suite or remote mutation was performed by this reviewer.

This is a derived-input binding review. It neither replaces the cited component mathematical reviews nor changes the rejected status of earlier failed modules. Actual compiler exit status, exact axiom reports and retained diagnostics must determine acceptance. No original H2 completion is claimed.
