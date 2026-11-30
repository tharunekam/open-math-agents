# Finite H2 credit prefixes

## Status and exact dependency

This packet contains five complete theorem attempts and literal guards.
**Kernel status: UNCOMPILED.** Independent source review has been requested.
The pure helper adapter accepts the source/guard pair and generates ten
expected source/guard axiom commands; no compiler was invoked by this author.

The dependency is the exact checked
`fleet_w01_w05/h2-credit-continuation/H2CreditTotals.lean`, SHA256
`3cc9fcf728a7b0ea38aba336a9cea9416eb632aa05e80d7cb0b53d84e79c0d3a`,
accepted in actual run `46360777107`. Its declarations are
`FleetH2Credits.row_credit_total_le` and
`FleetH2Credits.column_credit_total_le`. The new standalone source is those
exact bytes, two newlines, and the separate append. No dependency bytes,
existing helper files, or remote repository state were changed.

| Artifact | SHA256 |
| --- | --- |
| `FrozenCreditPrefixes.append.lean` | `27eaa0fac86ff8c14128f910927b9c13ae1a96e8d2635e51a40b20373ab6d2cd` |
| `FrozenCreditPrefixes.lean` | `9e8eb1a5f53a5f06e8c47c0abd94e13c43643214cbe27259642f42cfc8693393` |
| `FrozenCreditPrefixes.guard.lean` | `bf48644acea620f6fea1036c224c6a4996c8916c9f5a53f1cc6c141715cef4ff` |
| `declarations.json` | `7edfe70359cb5dc46aae478d179179ab8498edd58c348970b446b3c5ab500fec` |
| `verifier-input/assembled.lean` | `82dee8bc3728b8c778f85b3a0654576f00c7f202b7263e0cd3373ce98d38ce72` |
| `SOURCE_FREEZE.json` | `5050e4a5004e699ce7bb7664e03ccf232e820444080f8db7c458c97311a9d225` |

Only current-workspace inputs for `tharunekam/open-math-agents` were used.
There were no new external repository/API reads or remote actions.

## Prefix and exact accounting

For an allowance function on the actual finite host type, define

\[
C_a(t)=\sum_{u:\operatorname{Fin}(n)}
  \begin{cases}a(u),&u.val<t,\\0,&\text{otherwise.}\end{cases}
\]

The three generic theorems prove:

1. `credit_prefix_zero`: `C_a(0) = 0`.
2. `credit_prefix_step`: for `ht : t < n`,
   `C_a(t + 1) = C_a(t) + a ⟨t, ht⟩`.
3. `credit_prefix_bounds`: if every allowance is nonnegative, then for every
   natural stage `t`, `0 ≤ C_a(t) ≤ ∑ u, a u`.

The step proof splits the prefix indicator into the old prefix and the
singleton current host. Natural-number discreteness and `Fin.ext` justify
that no other host enters the prefix. Its equality does not need a sign
assumption. Nonnegativity is used only to compare the prefix with the total.

## Exact H2 allowances

Let `β = 4/(μ*p*n)`. The row allowance for a test `(v,k)` is exactly

\[
a_{v,k}(u)=
\begin{cases}
\beta\,w(u,k)\,|D_u\cap D_v|,&u<v,\\
0,&\text{otherwise.}
\end{cases}
\]

The column allowance for `(v,y)` is exactly

\[
b_{v,y}(u)=
\begin{cases}
\displaystyle\beta\sum_{k:y\in A_k}w(v,k)w(u,k),
 &u<v,\ y\in D_v,\ y\in D_u,\\
0,&\text{otherwise.}
\end{cases}
\]

The two concrete bundle theorems retain the checked credit theorems' exact
premises. In particular, the overlap bound is invoked only for distinct
hosts, incoming mass is assumed only for eligible `y ∈ A_k`, and the right
degree bound only for `y ∈ D_v`. The column bundle retains `μ ≤ 1` and
`p ≤ 1/4`; the row bundle does not add them.

`row_credit_prefix_bundle` and `column_credit_prefix_bundle` each provide:

- nonnegativity of every host allowance;
- zero initial credit;
- a nonnegative prefix uniformly bounded at every stage by, respectively,
  `8*p^2*n/μ^2` and `25*p^2*n/μ^2`;
- the exact current-host recurrence for every `t < n`;
- `C(t+1) = C(t)` for **every** `t ≥ v.val`, including `t ≥ n`.

The total bounds are direct applications of the already checked credit
theorems. The last equality follows term by term: an active allowance comes
from `u < v`, so both prefixes already contain that host once `t ≥ v.val`;
every inactive allowance is zero. The test's own host `u = v` therefore
contributes zero.

## Direct input to the concrete scheduler

For a row test `(v,k)`, instantiate the schedule's stage/history credit by

```lean
credit t old test := creditPrefix (rowAllowance D w μ p v k) t
```

The history argument is unused. At a stage `ht : t < n`, instantiate its
allowance by `rowAllowance D w μ p v k ⟨t, ht⟩`; define any totalized
outside-horizon branch to be zero. The generic step theorem gives precisely
the scheduler's credit recurrence, independently of which legal history or
choice is updated. Use `columnAllowance` in the same way for a column test.

The bundles separately supply the nonnegative allowance premise and the
uniform credit bounds required by the potential-to-loss bridge. Their
chronology agrees with the frozen-history load identities: both stop
incrementing at the prospective host. No final schedule, final destinations,
or H2 embedding is assumed by these prefix lemmas.

All three new definitions are expanded in the literal guards, including the
eligibility predicate and both destination-membership conditions in every
column expression. The declaration map names only the five new theorems;
the two checked dependency theorems are not counted as new results.
