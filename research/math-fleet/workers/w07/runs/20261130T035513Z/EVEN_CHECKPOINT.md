# Exact even-index integrality: assembled native-check candidate

This checkpoint advances the literal A086811 integrality formula to every even
index in its domain, subject to the complete native check of this new bundle.
The final theorem has only n >= 2, Even n, q prime, and n < q as hypotheses.
The n = 2 endpoint is symbolic in q and gives the exact value 3.

## Established baseline

The repaired 52-declaration bundle passed selected-repository native Lean run
[46355178180](https://github.com/tharunekam/open-math-agents/actions/runs/46355178180)
at commit 73d94c27c5b29b2a1b3be86110e3b24dc54e4656.
All ten checks, including the complete axiom audit, exited zero. The independent
review and extracted redacted evidence are preserved alongside this checkpoint.
No device execution is inferred from that hosted run.

## New proof assembly

The 114-declaration, 17-module candidate keeps all nine prior-stage Lean sources
byte-identical. It adds the actual coefficient and divisor-pairing sources from
this same repository's w10 work, new primorial/Bertrand arithmetic, and the exact
n = 2 calculation. The final theorem has no unproved pairing or coefficient
hypotheses. PrimeAvoidance supplies an additional arithmetic ingredient for the
separate all-index partition proof.

Only the published w10 proof source is reused. Its previous runtime/bootstrap
is not copied or executed. The new workflow uses the isolated pinned public
Mathlib project used by w07's verified baseline.

The bounded namespace scanner now inventories every nested w10 declaration,
rather than only selected lemmas. All 114 targets must receive actual axiom
reports, and EvenGuards checks the root-qualified literal target expression.
The fixed runtime, locking, process, privacy and axiom policies remain in force.

## Mathematical status

The ordinary all-index integrality reconstruction was already reviewed and is
a known result, not a new originality claim. Odd-index Lean integrality still
needs the concrete finite partition expansion and prime-valuation divisor
toggle. General nonnegativity remains unresolved.

The additional sign-research note records a precise positive grouped family
and exact failures of two tempting positivity mechanisms. Its finite
counterexamples do not refute the catalogue assertion. No finite probe is
promoted to an all-index theorem.

## Scope and handoff

All project operations in this continuation are confined to
tharunekam/open-math-agents. No other project source, credentials, private
automation prompt, device identifier, or environment dump is included.
The selected public Lean/Mathlib dependency graph is standard compilation input.

The verification README gives reproducible commands for an existing native
device runtime. No verified device executor has been observed. The existing
device request is retained without treating an inline dispatch as a device run.

The current bundle is a candidate until its exact-manifest native run,
literal formula guards, and complete axiom audit succeed. No official catalogue
acceptance, submission, merge, or full nonnegativity proof is claimed.
