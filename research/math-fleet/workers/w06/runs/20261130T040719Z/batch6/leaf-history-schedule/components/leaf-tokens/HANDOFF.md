# Actual omitted-leaf tokens and H2 reconstruction

## Status and scope

**Repaired after actual runs 46360777107 and 46363804420; current repair review and rerun pending.**
The source contains two explicit equivalence definitions and four theorem
proofs, with no admitted statement or proof placeholder. Six named guards
expand the token subtypes and request twelve paired axiom outputs. Parent-run
`46360777107` rejected the original combined leaf/history candidate. This
author did not invoke Lean or make a remote mutation. No complete token-family
kernel acceptance or exact target closure is claimed.

The concrete token errors were guest-binder type inference: an unannotated
`k` first occurred in `Fin k`, so Lean inferred a natural number before it
encountered `C k` or `host k`, which require `k : Set.Icc 2 n`. The repair
adds that exact type annotation to the positivity clause of `h2_token_fibers`
and the allowed/freshness premises of `h2_output_of_legal_schedule`, with the
same three annotations in the literal guards. All proof bodies and intended
domains and quantifiers remain unchanged. The original H2 declaration itself
fixes guest indices in `Set.Icc 2 n`.

The failed run's four generic token declarations and their guards printed
clean axiom reports; the two H2 specializations had recovery `sorryAx` after
their elaboration errors. Those recovery reports are failure evidence and
are not proof acceptance or authored admissions. The actual log also has
two separate history-guard errors, handled by the parent. The immutable
artifact and root history files were not edited. Exact before/after hashes,
the six-line diff, and diagnostic provenance are recorded in
`REPAIR_FROM_46360777107.json`; original component files are archived under
`before-run-46360777107/`.

This complementary family belongs to the parent-coordinated w06 run
`w06-complementary-lean-7cf1dcf2-f795-4b3e-bd68-1c5966f2a8e2`, generation 4.
It leaves the earlier potential and incidence files unchanged. The separate
Cauchy-Schwarz and deletion work is outside this family's scope.

## The exact domain

The H2 source uses

```lean
k : Set.Icc 2 n
C : (k : Set.Icc 2 n) → Set (Fin k)
{v : Fin k // v ∉ C k}
```

as the guest index and the guest's omitted-leaf type. The source-specific
wrappers retain these types literally. Their global token type is

```lean
Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}
```

Each token consists of its actual guest and actual original omitted leaf.
There is no replacement by a newly indexed set such as `Fin (w u k)`.

Given a host map, local tokens at `u` are the subtype whose original leaf
has host `u`. For a general dependent family `Leaf`, this type is abbreviated
by `FleetLeafTokens.AtHost Leaf host u`. The guards expand the abbreviation
to its explicit Sigma subtype.

## Fiber equivalences and counts

`host_fiber_equiv` gives the explicit equivalence

\[
\{(k,x):\operatorname{host}_k(x)=u\}
\simeq
\mathop{\Sigma}_{k}\{x:\operatorname{host}_k(x)=u\}.
\]

Its maps retain `k` and `x` and move only the host-equality witness between
the subtype and Sigma layers. `guest_fiber_equiv` then identifies the local
tokens of a fixed guest with that guest's original host fiber; its dependent
transport uses the asserted guest equality.

`token_fiber_card_data` derives four facts for finite guest and leaf types:

1. The total number of local tokens is the sum of the original guest-fiber
   cardinalities.
2. The local tokens carrying guest `k` have exactly that guest-fiber cardinality.
3. For any finite subset `Q` of local tokens, its guest-`k` fiber has cardinality
   at most the original full guest-fiber cardinality.
4. An actual leaf `x` gives positive weight at its own host, because `x` is a
   witness in that original fiber.

`h2_token_fibers` instantiates all four facts using precisely H2's definition

```lean
let w (u : Fin n) (k : Set.Icc 2 n) :=
  Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
```

The subset bound supplies the label-fiber premise of the incidence second
moment bridge after casting to reals and composing with `w u k ≤ W`. The
total count, combined with the source balance assumption, identifies the two
local bipartite side sizes.

The positive-weight fact preserves the source's conditional premises. For a
local token at `u`, rewrite its host-equality witness in
`0 < w (host k x) k` to obtain `0 < w u k`. Thus the near-degree hypothesis can
be invoked for that guest. For two tokens of different labels, the two such
witnesses supply both positive-weight hypotheses of the source codegree
estimate. The candidate makes no unconditional positive-weight assertion
about empty guest fibers.

## Reconstruction from a completed legal schedule

The generic theorem `reconstruct_embeddings` takes a destination function
on the dependent token type and exactly three kinds of schedule output:

| Input | Meaning |
| --- | --- |
| Per-host injectivity | Restricting `dest` to tokens with one fixed host is injective. |
| Allowed destinations | Every token's destination lies in its host set `D` and its guest set `A`. |
| Chronological guest freshness | For two leaves of the same guest, if the first host is earlier than the second, their destinations are different. |

The generic host type has a linear order. In the H2 wrapper it is exactly
`Fin n` with its standard order. Freshness is needed only in the forward
chronological direction, matching the used-destination invariant of a
host-by-host construction.

Define the proposed guest map by

\[
g_k(x)=\operatorname{dest}(k,x).
\]

If two leaves of the same guest have the same host and destination, local
injectivity identifies the two Sigma tokens and then their dependent leaf
components. If their hosts differ, totality of the host order supplies one
chronological direction and freshness contradicts equality of destinations.
This proves each `g k` injective and packages it as an embedding.

The allowed-destination condition transfers directly. Finally, for arbitrary
guests `k,l`, equal hosts and equal images again give equality of the local
tokens; applying the guest projection gives `k=l`. This is exactly the
same-host, equal-image implication required by H2.

`h2_output_of_legal_schedule` spells out the source's full dependent domain
and returns its exact concluding existential:

```lean
∃ g : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} ↪ Fin n,
  (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
  ∀ k l x y, host k x = host l y → g k x = g l y → k = l
```

It assumes a destination function with the three explicit schedule properties;
it does not assume guest embeddings or the concluding guest-label implication.
No graph packing existence is hidden in its premises.

## Remaining integration

This family does not construct a legal schedule. The quantitative H2 hypotheses
must still establish successive legal matching pools and preserve the chosen
history invariant. A complete adaptive schedule must then be converted into
one destination value for every original token, with the three properties
above. This theorem handles the subsequent dependent-domain reconstruction.

The already present source theorem `packing_of_leaf_assignments` starts with
guest embeddings, core freshness, and the host matching condition. The present
bridge precedes it: it produces H2's guest embeddings from completed token
assignments. It does not duplicate that existing graph-packing theorem.

No restrictions on `μ,p,d` appear in reconstruction because those parameters
control existence of the schedule, not this final logical implication. Their
absence from this helper is not a claim to prove H2 without its nine estimates.

## Source binding

The [immutable H2 source](https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean)
was re-read before writing this family. Its local bytes were rehashed:

* Commit: `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.
* Git blob: `66668b714da69477fcc672afcba8906d04f32be6`.
* SHA256: `c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`.

The mathematical reconstruction is section 7 of the
[reviewed H2 argument](https://github.com/tharunekam/open-math-agents/blob/1b3d03c391b7b7231d7669f2396f86eb45263115/research/math-fleet/workers/w05/reviews/20261130T0331Z/erdos743/H2_MATH_PROOF_AUDIT.md),
at commit `1b3d03c391b7b7231d7669f2396f86eb45263115`, Git blob
`91b166d50ae35565e3d1092d8209152d33d0e555`, SHA256
`49d3edfeadbe28f804ccd61bafd694c6335ed9d816bfc56ebdf0c5ad73c13a17`.

Only the selected owned repository and this conversation's workspace were
used. No other repository or private conversation was accessed.

## Compiler checks still pending

The exact source and guards need compilation in the pinned environment.
Specific API and elaboration points are the dependent equivalence inverses,
`Nat.card_congr`, conversion by `Nat.card_eq_fintype_card`,
`Fintype.card_sigma`, `Fintype.card_subtype`, `Fintype.card_pos`, and the
`Sigma.mk.inj`/`eq_of_heq` projection in the injection proof. The finite
instances for the literal `Set.Icc` and omitted-leaf subtypes also need to
elaborate in the wrapper, as they do in the original source's finite sums.

The guards bind both equivalence types and all four theorem statements with
expanded token domains. All twelve axiom outputs and the actual compiler
diagnostics must be retained before reporting a kernel result. Any source
repair requires new hashes and a refreshed independent review binding.

## Second actual compiler repair: run 46363804420

The explicit guest annotations resolved the earlier index-type errors. The next run exposed abstract Classical versus concrete decidable instances in one filtered-cardinality specialization and one intersection-membership specialization. The current proof retains the generic total, guest-fiber and positivity facts, rebuilding only the concrete subset-filter bound; it transports reconstruction membership through `Finset.mem_inter` before and after applying the generic theorem. All six public headers and all guard bytes are unchanged from the annotated revision. The exact diff and diagnostic bindings are in `REPAIR_FROM_46363804420.{diff,json}`; no actual artifact or parent history file was edited. Acceptance remains pending.
