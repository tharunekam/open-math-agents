# Independent review of the end-to-end H2 attempt

**Source review PASS; kernel verdict pending.** No mathematical gap, quantifier change, circular availability assumption, or definite new source defect was found in the two root theorem bodies. No change is requested. This review does not assert Lean acceptance of the final theorem or its still-pending dependencies.

## Exact source and original statement

- Root append: `59030a638d914d3ab5c8eb7535ca92e40f4563a0331b1f2cd9f5c1c9216e6b46`.
- Root guard: `c550b349566320fd17a6e9b2265454699f54f82896cfb42d0d8c29e0a4590864`.
- Original target: `c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`.
- Declaration map: `ac0a5f3030a4237afb1edb9690a2553ebcd836c2bc9f3824858f323312277615`.

I independently extracted `H2` from the pinned original reduction source and compared it with both `h2_matching_exists` and `original_h2_guard`, ignoring only whitespace. All three expressions are identical. The finite theorem's guard repeats its source head literally after renaming the declaration. The root append contains no admitted theorem or new axiom declaration.

The original source is `tharunekam/open-math-agents`, commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, reduction `Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean`, blob `66668b714da69477fcc672afcba8906d04f32be6`.

## Mathematical composition

All nine original hypotheses are present. The finite result substitutes the explicit `d = μ²p/4096`; the final theorem chooses `q = μ⁴/65536` first, then this positive `d` after `p` is given. The eventual size and logarithmic threshold depends only on those numerical parameters and precedes every choice of `C`, `host`, `D` and `A`. Thus the original dependency order of the quantifiers is preserved.

The source's conditional H5 gives the upper right-degree bound only for a destination in the relevant `D(v)`. Together with the original overlap, guest-mass and eligible incoming-weight hypotheses, it supplies the deterministic credit bounds. Positivity of the increment scale and its small-fiber inequality come from the separately checked numerical parameter lemmas.

The local availability argument is not circular. `Good t old` is the conjunction of legal partial history and the potential bound. For every such state, the potential-to-budget theorem bounds every frozen row/column load, and the current assigned-domain property proves the required membership of old assignments in the current used sets. Those are precisely the inputs to the separately constructed optional-pool theorem. The local pool is defined as empty when `Good` fails. Consequently, any member of a selected pool implies `Good`, which correctly discharges the generic schedule theorem's local-choice interface even though that interface only states a legal-history premise.

Initial accounting identifies the initial potential with the finite test count. The chosen pool's bounds and means give adaptive availability; the concrete load and deterministic credit identities give the exact next-step accounting. The generic finite schedule theorem then preserves legal history and potential through all `n` host stages. No completed assignment is assumed at any earlier point.

At the terminal stage every host lies below `n`, so the schedule supplies an actual total destination function. Its host injection restricts to each actual host fiber. Its guest injection prevents equal images at distinct ordered hosts. The token reconstruction theorem therefore produces the original dependent guest embeddings, with their original allowed destinations and the required same-host equal-image implication. No replacement leaf domain or stronger global cross-guest injection is introduced.

## Compiler boundary

The current proof is a complete attempted composition, not a kernel verdict. No compiler or mathematical test was run by this reviewer. The remaining practical risks are elaboration of large dependent local definitions, finite-order definitional reductions and decision-instance transports, plus the actual status of all dependency families. The source and mathematical review found no concrete repair to request; the guarded full compilation remains necessary.
