# Independent review: leaf-token fibers and reconstruction

## Verdict

**Ordinary mathematical review: PASS. Exact-type and statement-guard review:
PASS. Source inspection: no definite elaboration defect found. Kernel status:
UNCOMPILED.** No compiler or numerical test was run by this reviewer, and no
author file was edited.

This review concerns two explicit equivalence definitions and four theorems.
The auxiliary `AtHost` abbreviation is expanded in the guards. The packet
provides cardinality interfaces and reconstruction from explicit completed-
schedule outputs. It does not establish existence of that schedule or close
the exact H2 target.

## Exact reviewed bytes

All three author files are in
`session-local/fleet_w01_w05/h2-token-continuation`.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `LeafTokenReconstruction.lean` | 8140 | `4acf9350ca10d97fd0c558c6c4f2c075408a754cd93a6fb2efe392a18648691c` |
| `LeafTokenReconstructionGuard.lean` | 4786 | `a63b1b2ef683de8da6eab1de85eb9fc72048ff0df6bddb91ffe3bc6875f211af` |
| `declarations.json` | 773 | `a21b79dd8972f4e2d46a9752fb2a3cefb54eb3ec388acf274ea1e22aa08dad30` |

The original target was compared directly against the local
`fleet_w01_w05/TargetReduction.lean`, 12022 bytes, SHA256
`c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`.
Its pinned repository source is
`reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean`
at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221` in
`tharunekam/open-math-agents`. No external repository or remote source was
accessed during this review.

## Dependent equivalences

`FleetLeafTokens.host_fiber_equiv` identifies

    {t : Sigma Leaf // host t.1 t.2 = u}

with the dependent sum over k of the original leaf host fibers. The forward
and inverse functions only reassociate the same index, leaf, and host proof.
Their structural inverse proofs do not replace the original leaf domain or
discard its dependent index.

`FleetLeafTokens.guest_fiber_equiv` then restricts the host-local tokens to
the guest label k. Its forward function explicitly substitutes the equality
of the dependent guest indices before extracting the leaf; its inverse
reintroduces exactly the guest k and the original leaf. The dependent
transport is therefore mathematically correct. The inverse proofs reduce
after the displayed constructor cases and equality substitution, with proof
irrelevance for proposition-valued subtype fields where needed.

Both equivalences remain valid without finiteness assumptions. The later
cardinality theorem supplies the finite-type assumptions when needed.

## Four count facts

`FleetLeafTokens.token_fiber_card_data` correctly proves all four facts:

1. The total number of tokens at u is the sum of the original guest host-
   fiber cardinalities, using the first equivalence and dependent-sum counts.
2. The cardinality of the guest-k subset of the host-local tokens is exactly
   the original guest-k host-fiber cardinality, using the second equivalence.
3. A finite subset Q of those actual host-local tokens has at most that many
   guest-k tokens. The source compares Q's filtered set with the full filtered
   `Finset.univ`; there are no copied or auxiliary tokens.
4. An actual leaf x witnesses nonemptiness of the host fiber at host(k,x), so
   its Nat.card is strictly positive.

The last fact is precisely what is needed before applying the target's
conditional degree and codegree hypotheses to an actual token. It does not
assume that every guest has positive weight at every host. Empty guests,
unused hosts, and empty finite subsets remain valid cases.

Finiteness is explicit for the index type and every leaf type. The host
type need not be finite for these identities. Thus Nat.card is never used
as a misleading zero for an infinite token type in this theorem.

## Reconstruction argument

`FleetLeafTokens.reconstruct_embeddings` starts from a supplied destination
function on the complete dependent token domain. Its assumptions separately
state local injectivity, membership in the allowed destination intersections,
and chronological same-guest freshness.

For tokens with equal hosts and equal destinations, both tokens can be
placed in the same host-local subtype. The second token's host proof uses
the symmetric host equality, in the correct direction. Local injectivity
then gives equality of those subtype elements, hence equality of their
underlying dependent tokens.

For two leaves of a fixed guest with the same destination:

- Equal hosts give equality of their dependent tokens and hence equality of
  the leaves. The source extracts the second-component heterogeneous equality
  from the Sigma equality, then converts it to ordinary equality because the
  guest index is the same.
- Unequal hosts are strictly ordered in one direction because H is a linear
  order. Freshness excludes equal destinations in either direction; the
  reverse-order case correctly reverses the destination equality.

This proves injectivity of each guest's destination function and constructs
the actual `Leaf k` embedding. Legality transfers by its definition. Finally,
equal hosts and equal destinations for any two guests give equality of the
whole tokens, so projection to their guest indices proves k=l.

The proof requires no global injectivity across different guests at different
hosts, and it does not silently strengthen H2 to such a condition. The
chronological freshness assumption is used only within one guest. No finite
order, positivity, or nonempty-domain hypothesis is missing from this generic
reconstruction theorem.

## Exact H2 wrappers and guards

`FleetLeafTokens.h2_token_fibers` instantiates the generic count facts with
the literal source domain

    k : Set.Icc 2 n,
    {v : Fin k // v notin C k}.

Its weight is the exact original Nat.card host-fiber definition. It neither
replaces those leaves by indices of the same cardinality nor changes the
host function.

`FleetLeafTokens.h2_output_of_legal_schedule` returns exactly the concluding
existential read in the original H2 declaration: embeddings of those original
omitted-leaf subtypes into `Fin n`, membership in `D(host(k,x)) intersect A(k)`,
and the equal-host/equal-destination implication k=l. This equality of the
output interface is a source comparison, not a claim that the full H2 premise
has been discharged.

All six named guards preserve their intended types. The two equivalence
guards spell out the host-token subtypes; the theorem guards spell out the
four cardinality facts, all completed-schedule hypotheses, and both original
omitted-leaf wrappers. The literal subtype expansion prevents an unnoticed
weakening through the AtHost abbreviation. The metadata lists exactly these
six declaration/guard pairs and requests twelve axiom outputs.

## Source/API review and remaining verification

The uses of `Nat.card_congr`, `Nat.card_eq_fintype_card`, dependent-sum and
subtype Fintype cardinalities, finite subset cardinality monotonicity, and
`Fintype.card_pos` match their intended mathematical types. The Sigma
injection and heterogeneous-equality step have the correct equality
direction and target type. No definite source defect was found.

Actual elaboration must still confirm the pinned-runtime API signatures,
dependent inverse reductions, instance synthesis for the omitted-leaf
subtypes, and the `Sigma.mk.inj`/`eq_of_heq` step. No source fix is requested
on current evidence. The source contains no observed placeholder, added
axiom, or unsafe proof command.

The next check should compile the exact source followed by its exact guards,
retain all six declaration checks and twelve actual axiom lists, and preserve
compiler metadata, exit code and diagnostics. Any modification requires a
new exact-byte review binding. The missing global schedule existence and
its graph-specific quantitative premises must remain separate obligations.
