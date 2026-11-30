# Independent source review: explicit H2 parameters

**Verdict: source review PASS; kernel verdict pending.** The five mathematical statements, their quantifier order, and the five literal guards pass this independent review. No author file was edited; no compiler or numerical test was run. The packet does not prove the graph-specific H2 conclusion.

## Exact packet

The author directory is `fleet_w06_w10/continuation/h2_parameters` in the current workspace.

| File | SHA256 |
|---|---|
| `H2ParameterChoices.lean` | `d150b0bb32e0f57210b659bb76d3e91717a87a0467746c9152d2cfb61d30ee41` |
| `H2ParameterChoices.guard.lean` | `3dd6c65737227775c710ef09f60bae88e17d501b7ac417dd819891d42a23f169` |
| `H2ParameterChoices.declarations.json` | `ee5ef32b99ed39d90a4f4f860fc64e82a09e3f2d5da27dbc338923cdd7d158cc` |
| `verifier-input/guard.lean` | `330fd175a990581ee41ff85b597a8421fc2a793f3851865be59e2fca4594d5b1` |
| `SOURCE_FREEZE.json` | `63881be5d1e31fced08a5e5dd722a63613129e253e710dab472e5d82e1c2cb2f` |

The public namespace is `FleetH2Parameters`; the five names are `parameter_choices`, `eventually_size_and_log_bounds`, `increment_scale_bounds`, `natural_ceil_pool_bounds`, and `explicit_h2_parameter_prefix`. All five guard statement heads are literally identical to their corresponding source statements after the theorem names. In particular, the exact q/d equalities, eventual natural-number quantifier, real casts, and natural ceilings are retained. The verifier source equals the author source byte for byte. The verifier guard removes exactly ten standalone axiom-print lines and preserves every other byte.

## Mathematical checks

1. **Small constants.** For 0<mu<=1, multiplying inequalities by nonnegative powers gives mu^4<=mu^2<=mu<=1. Hence q=mu^4/65536 is positive. Every 0<p<q has d=mu^2*p/4096>0, p<=mu/4096, p<=1/8, and p<=1/4. The proof preserves the exact strict threshold p<q; it does not replace the chosen q with a larger value. The weaker derived small-p inequalities are sufficient for their stated downstream uses.

2. **One eventual threshold.** The source chooses a natural N strictly above max(2,max(32/(mu*p),exp(8/mu))). For every natural n>=N, real casts preserve order, so n>=2 and n>=32/(mu*p). Clearing the positive denominator gives mu*p*n/2>=16. Since exp(8/mu)>0 and exp(8/mu)<=n, monotonicity of log and log(exp x)=x give log n>=8/mu. This proves a single eventual conjunction, including mu=1 and arbitrarily small positive mu or p, without any approximate numerical exponential calculation.

3. **Increment scale.** The logarithm bound implies log n>0 and mu*log n>=8. Thus W=(mu^2*p/4096)*n/log n is positive. Multiplying the last inequality by nonnegative mu^2*p*n yields exactly

       8*mu^2*p*n <= log(n)*mu^3*p*n,

   which, after division by the positive logarithm and the fixed rational constants, is W<=mu^3*(p*n/2)/16384. No mu<=1 premise is required in this standalone theorem, and none is silently used.

4. **Natural pool degree.** If x=mu*m>=16, then x/2>=8. The natural ceiling K=ceil(x/2) satisfies x/2<=K<x/2+1<=9*x/16. Therefore K is a positive natural number, and the displayed real lower and upper bounds hold. The endpoint x=16 is covered. Separate signs for mu and m are unnecessary because the hypothesis already controls their product.

5. **Existential composition.** The final theorem first fixes q, then chooses d for each p in the exact interval, then supplies one eventual conjunction for n. It uses m=p*n/2 in the scale and ceiling conclusions. All witnesses agree definitionally with the exact formulas, and every denominator is positive before an inequality is cleared.

## Target and quantifier discipline

The reviewer re-read the immutable H2 declaration in local `fleet_w01_w05/TargetReduction.lean`, SHA256 `c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`, from repository `tharunekam/open-math-agents`, commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, path `reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean`, blob `66668b714da69477fcc672afcba8906d04f32be6`.

Its order is: mu with 0<mu<=1; positive q; every p in (0,q); positive d; eventually natural n; then the arbitrary C, host, D, and A data. The parameter packet respects this order. Its threshold depends only on mu and p, before any graph, leaf, or history data are supplied. The additional exact equalities pin the witnesses rather than weaken the target. The numerical choices and thresholds match section 1 of the frozen ordinary proof SHA256 `49d3edfeadbe28f804ccd61bafd694c6335ed9d816bfc56ebdf0c5ad73c13a17`.

## API assessment and compiler boundary

No authored admission, axiom, constant declaration, or unsafe construction was found. The real-polynomial steps only clear positive variable denominators or fixed positive rational denominators. The natural/real conversions and the final nested conjunction are consistent by inspection. No definite API or elaboration defect was found.

The reviewer independently fetched two exact examples from the selected repository, both at commit `db230c690cf156e619ea19c172a35d978480b80e`. `proofs/oeis-a338020.lean`, blob `25157c8d258a7ac0e11f14457117eb7b4cc0747a`, uses `Nat.le_ceil` with the real argument and `Nat.ceil_lt_add_one` with its nonnegativity proof. `proofs/mo-106117.lean`, blob `62d3845a1db7eda85bb6f02eea31a4d804b31d19`, uses both `eventually_atTop.mpr` in the displayed natural-threshold form and `exists_nat_gt` on a real expression. Exact URLs and observed lines are in this review's `API_SOURCES.json`. No other repository was read. These examples support the API shapes; they are not compilation evidence for this packet.

Actual Lean elaboration must still verify the arithmetic tactics, casts, ceiling applications, filter proof, and all five guards. Ten paired axiom reports must exclude `sorryAx`. The remaining H2 work includes the actual residual relations, schedule invariants, per-stage matching choices, and reconstruction. This numerical packet does not assume or claim their completion.
