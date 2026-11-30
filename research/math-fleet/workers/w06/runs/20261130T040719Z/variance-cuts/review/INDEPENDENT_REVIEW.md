# Independent review: finite variance and residual cut bounds

Reviewer: `/root/fleet_w01_w05`. Author: `/root/fleet_control`.

**Mathematical review: PASS. Exact-statement guards: PASS. No definite source
or API defect found. Kernel verification remains UNCOMPILED.**

## Exact inputs

Directory: `fleet_control/continuation/variance_cuts/`.

| File | SHA256 |
| --- | --- |
| `FiniteVarianceCuts.lean` | `5f16123d03e48d8b2e2a837d022b1e50549e1544b14afb285217c082e108ab9b` |
| `FiniteVarianceCuts.guard.lean` | `b22a968475f73ea000a4b6246abdbe470ea3b1c8814dbccc69c552d9e32117e5` |
| `declarations.json` | `cfc3ea2cf1d40742b6602c6cda034a9c323fc49087e8810e829bf43df4a5f9fc` |
| `verifier-input/source.lean` | `5f16123d03e48d8b2e2a837d022b1e50549e1544b14afb285217c082e108ab9b` |
| `verifier-input/guard.lean` | `dd159f07250346f66d0ceeccabaa68a2d007a01f95c94d6ef789970d6d05fd6f` |

The verifier declaration map has the same hash as the author declaration map.
A direct comparison shows that the normalized verifier guard removes only
the ten `#print axioms` commands. Its five theorem declarations and their
root-qualified applications are unchanged. Those axiom commands still need
to be generated/executed by the actual verification harness; no axiom output
was observed in this review.

No author file was edited. No compiler or numerical test was run. Two exact
owned-repository source files were fetched to check the principal Cauchy and
subset-sum APIs. There were no remote mutations.

## Mathematical checks

### 1. `sum_ge_center_sub_error`

Let `b=|B|`, `δ=Σ_B(f-center)`, and `r=error*b`. Nonnegative square terms and
`B⊆T` transfer the global variance bound to `B`. Finite Cauchy-Schwarz gives
`δ²≤b*Σ_B(f-center)²≤error²b²=r²`. Because `error≥0` and `b≥0`, `r≥0`.
If `δ<-r`, then `(δ+r)(r-δ)=r²-δ²<0`, contradicting the square bound.
Thus `δ≥-r`, which rearranges to the stated lower sum bound.

The center may have either sign. The proof also covers `B=∅`; it does not
divide by `b` or silently assume positive cardinality.

### 2. `lower_sum_after_deletions`

Summing `before(y)-deletion≤after(y)` over `B` and combining with the initial
density bound gives the stated result. Neither values nor deletion need a
sign assumption for this purely additive implication.

### 3. `moment_bound_le_cut_budget`

All multiplication directions are justified by the displayed signs. From
`p≤μ/4096`, `m≥0`, and `t≥μm/8`,

\[
4pm\le\mu m/1024\le t/128.
\]

This bounds the first moment-budget term by `μ²s²t/128`.

The two side thresholds give `st≥μ²m²/64`. Multiplying by `μ≥0` and combining
with `W≤μ³m/16384` yields `256mW≤μst`. Multiplication by `μs≥0` then yields
`256μmWs≤μ²s²t`. Since `p≤1` and `μmWs≥0`, the second term is at most
`2μmWs≤μ²s²t/128`. The sum is

\[
\mu^2s^2t/64=(\mu s/8)^2t.
\]

No upper bound on `μ` is needed. Zero parameters and non-strict threshold
equalities are covered. The H2 ordinary argument's stricter bounds imply
these sufficient hypotheses; proving that instantiation remains separate.

### 4. `large_cut_lower_bound`

Apply the first theorem with center `μs` and nonnegative error `μs/8`.
The preceding numerical estimate provides its exact variance premise. The
resulting coefficient is `1-1/8=7/8`, with no extra cardinality factor.

### 5. `large_cut_after_bounded_deletion`

The deletion hypothesis is a per-selected-column loss bound of `μ²m/128`.
The row-side threshold gives

\[
\mu^2m/128\le\mu s/16.
\]

Subtracting this from the `7μs/8` initial coefficient leaves at least
`13μs/16`; multiplication by `|B|≥0` proves the final bound. There is no
missing factor of two: the hypothesis already bounds the total loss in each
column. Any application must establish that total-loss premise for its
actual residual graph.

## Guards, API evidence, and limits

All five guards preserve every premise and the exact constants. There is no
replaceable abstract density or variance definition in their conclusions.
The source contains no proof placeholder, new axiom, `native_decide`, or
assumption of a completed packing or matching pool.

The reviewer independently fetched these immutable sources in the selected
repository, both at commit `3203d50bc2849586d20b24686804382926d0bab6`:

* [proofs/mo-330944.lean](https://github.com/tharunekam/open-math-agents/blob/3203d50bc2849586d20b24686804382926d0bab6/proofs/mo-330944.lean),
  Git blob `4f00cde81c81d5e12ae76f2b4c44d00c2945bfd0`, uses the same
  constant-one finite Cauchy inequality and the same nonnegative-subset-sum
  callback shape.
* [proofs/mo-407449.lean](https://github.com/tharunekam/open-math-agents/blob/3203d50bc2849586d20b24686804382926d0bab6/proofs/mo-407449.lean),
  Git blob `da9f0f21710c16a6ec0121126089906655c9240d`, confirms the fully
  qualified `Finset.sum_mul_sq_le_sq_mul_sq` with finite set and two functions
  as positional arguments.

The finite-sum normalization and polynomial tactics look consistent by source
inspection. Exact elaboration, all ten theorem/guard axiom outputs, and the
compiler exit status still require the owner-controlled run. No concrete fix
is requested. Any changed source or guard bytes require a new review binding.

These lemmas establish a variance-to-cut implication under explicit hypotheses.
They do not supply the incidence graph, its variance assumptions, the residual
deletion invariant, matching-pool existence, or complete H2 target closure.
