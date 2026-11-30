# Concrete history scheduling: independent revision-2 review

**PASS for ordinary mathematics, expanded guard fidelity and exact source binding. The four new declarations remain UNCOMPILED.**

The reviewed source is `34d33e726ff94b9d4ecade789255471c174d5f7852d0456c0d91f2251033f4ae`, append `ccd76851d11db263d13476c40dc4087b3b5ad081dcbb1a894796f89a6d718278`, final guard `7407c734595c853aaa7058bff3e43190bcd93920c64af1736907fc008e01bccb`, and declaration map `e9936513a473a21da3263b193ebe0fee60c932610e923dacab0b42c877d0aa67`. Repository scope is `tharunekam/open-math-agents` and its current session artifacts.

## Mathematical findings

The initial invariant correctly states that exactly the tokens with host value below zero are assigned. Its remaining admissibility and injectivity clauses are vacuous. The successor proof uses current-host coverage, legal and injective choices, and freshness against previous same-guest destinations. The old assigned domain union the current host is exactly the domain below the next stage. Both same-host and same-guest injectivity are preserved; no completed successor is assumed.

At stage `n`, each token's host lies in `Fin n`, so the invariant supplies an actual assigned destination. Classical choice constructs `dest`, with exact agreement between terminal history and `some (dest x)`. Admissibility and both injectivities follow from that agreement. The edge case `n = 0` is valid: a token would yield an inhabitant of `Fin 0`. No nonemptiness of the destination type is required.

The main scheduling theorem correctly includes the counter in its state and requires counter equality in the validity predicate. This makes arbitrary stage-dependent load and credit functions fit the checked state-based adaptive-potential theorem. Availability is required only for valid states whose potential is bounded by the initial potential. Local correctness and exact accounting establish the preservation premises. Projection back to histories uses the clock equality and claims the potential bound only through stage `n`. The actual final destination function is derived from the terminal invariant; it is not an assumed scheduling output.

## Guards and exact assembly

All four guards explicitly expand the assigned-domain, admissibility and two injectivity clauses, together with the host update and finite exponential potential where used. They preserve the horizon, quantifiers, local-choice premises and restricted availability. Revision 2 annotates exactly six empty-history lambdas in the initial guard with `Token` and `Option Destination`. This fixes the type context lost by expanding the invariant. Reversing only those six annotations reproduces revision-1 guard SHA256 `009d9c4ae9f7678fc3a926e269f42e8fa5c5528bc95cd0866db9ef7821281a05`; all other guard bytes, source and map are unchanged.

The standalone source reconstructs exactly from checked potential source `17244f225fa92ff7a2150c0356114f54fe948e4bd5f65d7f7834d6bb275c75e2`, HostHistory source `1d2d8b8bd4a46bba0700479a36005a1439f2e8a9f63b50debf3e1170ab588817` with only its duplicate leading import removed, and the exact append. The potential dependency equals the successful run-46357744652 artifact bytes. HostHistory's prior clean source reports do not make its failed combined module accepted; the repaired guard rerun remains pending at this review.

Pure adapter assembly passes and produces eight paired axiom commands. The exact assembled SHA256 is `8b2c5b5365b01facff185218457d59196c8ed8ddb3f803d4c56582658041d17f`. No compiler, new test suite, author-file edit or remote mutation was performed by this reviewer.

This supplies a conditional finite-history construction. The original H2 application still needs to establish its concrete local pools, numerical availability and exact load/credit accounting. No original-target closure or kernel acceptance is asserted. No further definite source defect was found.
