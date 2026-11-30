# Explicit H2 parameter choices and eventual thresholds

## Status

This packet supplies five complete attempted Lean proofs, five literal
original-statement guards and ten axiom-print requests. It is **UNCOMPILED**.
It is a complementary instantiation layer for the H2 helper chain, not a
proof of the parent target or a complete matching schedule. No previous
frozen source was changed; no numerical test or remote mutation was run.

All source inputs and API examples are inside `tharunekam/open-math-agents`
or the current task workspace. Exact example paths, commits and Git blobs
are in API_SOURCES.json. The original local TargetReduction.lean and the
H2 ordinary audit are bound in SOURCE_FREEZE.json.

## Five results

1. `parameter_choices` sets q=mu^4/65536. For 0<mu<=1 it proves q>0 and,
   for every p in (0,q), positivity of d=mu^2*p/4096 together with
   p<=mu/4096, p<=1/8 and p<=1/4. The proof uses mu^4<=mu and the exact
   strict threshold; it does not change q or weaken that threshold.
2. `eventually_size_and_log_bounds` proves that, for any positive mu,p,
   eventually natural n satisfies n>=2, mu*p*n/2>=16 and log n>=8/mu.
   It chooses a natural integer above the explicit real maximum

       max(2, max(32/(mu*p), exp(8/mu))).

   Every subsequent natural n is above all three bounds. The linear-size
   implication clears the positive mu*p denominator; the logarithm follows
   by applying log to exp(8/mu)<=n. No asymptotic limit-composition premise
   or approximate numerical threshold is used.
3. `increment_scale_bounds` proves positivity of

       W = (mu^2*p/4096)*n/log n

   and the exact upper bound W<=mu^3*(p*n/2)/16384 from positive mu,p,n and
   log n>=8/mu. The logarithm is positive before division. Multiplying the
   logarithm bound by mu gives 8<=mu*log n; multiplication by nonnegative
   mu^2*p*n and rational normalization gives the stated coefficient.
4. `natural_ceil_pool_bounds` assumes 16<=mu*m and proves that the natural
   K=ceil(mu*m/2) is positive and satisfies

       mu*m/2 <= K <= 9*mu*m/16.

   The proof uses the ordinary natural-ceiling bounds and
   mu*m/2+1<=9*mu*m/16. No extra positivity hypothesis on mu or m separately
   is needed for this standalone product-bound statement.
5. `explicit_h2_parameter_prefix` assembles the precise numerical
   existential order: choose q>0 with q equal to the given fraction; for
   every p in (0,q), choose d>0 with d equal to its fraction; then eventually
   natural n satisfies every size, logarithm, scale and ceiling bound above.
   The statement keeps the equalities pinning q and d and spells out all
   denominators and real casts.

## Quantifier discipline and edge cases

The threshold depends only on mu and p. It is chosen before C, host, D, A,
or any graph/history data are introduced. This is exactly the independence
needed by H2's eventual natural-number quantifier. The case mu=1 is included;
arbitrarily small positive mu is handled by existence of a natural number
above a real exponential, without an approximation to that number.

The ceiling bound applies already at mu*m=16. The eventual proof supplies
that bound with m=p*n/2 and obtains natural K>0 explicitly. Real logarithms
are used only on positive arguments, and all variable denominators have a
positivity proof before an inequality is cleared.

These results supply numerical hypotheses used by the separate budget,
variance/cut, factor-capacity and credit-total helpers. They do not prove
the actual graph degree/codegree assumptions, establish the schedule-state
invariants, or construct the final guest embeddings.

## Guards and verifier intake

The five guards repeat the full statements, including the existential q/d
equalities, all eventual conjuncts, exact natural ceiling and real casts.
H2ParameterChoicesAudit.lean is the unnormalized author source followed by
the original guards and print requests. Under verifier-input/, the source
and declaration metadata are identical copies; only standalone #print axioms
lines are removed from the guard. The deployed adapter's pure source-policy
and assembly check supplies a separate deterministic assembled file and ten
named axiom requests. Those intake checks do not invoke Lean.

Root should obtain independent exact-source review and compile the combined
next helper family in the pinned environment. Preserve all author and
normalized-input hashes, the exact declaration list, compiler diagnostics,
exit code and actual axiom reports. No source should be called kernel-checked
until that run succeeds.
