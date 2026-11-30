# Concrete partial histories from adaptive potential scheduling

## Status and provenance

Four complete Lean theorem attempts, with four literal statement guards, are
frozen for independent review and actual compilation. **UNCOMPILED** applies
to this new packet. The pure source-policy/assembly adapter passes and emits
eight source/guard axiom requests; that operation invokes no compiler.

The standalone source concatenates these exact dependencies:

1. The checked potential/scheduling source, SHA256
   `17244f225fa92ff7a2150c0356114f54fe948e4bd5f65d7f7834d6bb275c75e2`,
   accepted in actual run `46357744652`.
2. Root's HostHistory source, SHA256
   `1d2d8b8bd4a46bba0700479a36005a1439f2e8a9f63b50debf3e1170ab588817`.
   All five source reports were clean in run `46360777107`; two guards in
   that combined module required separate repairs and await their rerun.
3. `ConcreteHistorySchedule.append.lean`, with the four new proofs.

Only the repeated leading `import Mathlib` line is removed from HostHistory.
The exact dependency paths, byte counts, and assembly rule are bound in
`SOURCE_FREEZE.json`. Existing files were not edited. All inputs are from the
current workspace for `tharunekam/open-math-agents`; no remote actions or
additional repository/API lookups were performed by this author.

| Artifact | SHA256 |
| --- | --- |
| `ConcreteHistorySchedule.append.lean` | `ccd76851d11db263d13476c40dc4087b3b5ad081dcbb1a894796f89a6d718278` |
| `ConcreteHistorySchedule.lean` | `34d33e726ff94b9d4ecade789255471c174d5f7852d0456c0d91f2251033f4ae` |
| `ConcreteHistorySchedule.guard.lean` | `9a9f4be0fa4a4dd85dbd5d92e4723f9b35388faea50c1ed0985806912320ce29` |
| `declarations.json` | `e9936513a473a21da3263b193ebe0fee60c932610e923dacab0b42c877d0aa67` |
| `verifier-input/assembled.lean` | `b44bbe9e5d0e472829ce42f80ebe4e7bbc569c6931a124e5dd636d35bf35bd3d` |
| `SOURCE_FREEZE.json` | `0cdbf14747c008c33bdddcdbf9cf929d3787b283d9e2897272fb07760ce01716` |

Revision 2 changes only six empty-history lambda occurrences in the initial
literal guard to explicitly specify `Token` and `Option Destination`.
Expanding the invariant had otherwise removed the type context for the
first existential. The source and the other three guards are unchanged.

## Four proved interfaces

`ValidHistory host label admissible t old` means exactly:

- a token is assigned if and only if its host value is less than `t`;
- every assigned token/destination pair is admissible;
- assigned destinations are injective among tokens of the same guest;
- assigned destinations are injective among tokens at the same host.

**`valid_history_initial`** establishes all four properties for the constantly
`none` history at stage zero. No token, guest, or destination nonemptiness is
assumed.

**`valid_history_after_step`** derives validity at `t + 1` from validity at
`t` and the selected choice's current-host coverage, admissibility, local
injectivity, and freshness against old destinations of the same guest.
The existing HostHistory lemmas prove the domain union and three invariant
updates. The remaining finite-host arithmetic is

\[
host(x).val<t\ \lor\ host(x)=\langle t,h_t\rangle
\quad\Longleftrightarrow\quad host(x).val<t+1.
\]

The proof uses natural-number arithmetic and `Fin.ext`; it does not assume
that a valid successor exists.

**`total_destinations_of_valid_history`** uses `host(x).isLt` at stage `n`
to obtain a concrete assigned destination for every token. Classical choice
then returns a function `dest : Token → Destination`, its agreement with the
terminal history, admissibility, and both injectivity properties. The case
`n = 0` is valid: a token would supply an element of `Fin 0`, so the assignment
claims are vacuous.

**`exists_concrete_history_schedule`** constructs the full sequence and this
destination function from the explicit availability and accounting premises.
Its conclusion includes the empty initial history, validity and the initial
potential bound at every stage through `n`, an actual pool choice realizing
each host update, terminal agreement with `some (dest x)`, admissibility,
and both injectivity properties.

## Why the adaptive theorem applies

The state is the pair `(counter, history)`. At stage `t`, state validity
requires `counter = t` as well as the concrete history invariant. The
state-based load is `load counter history`, and similarly for credit. This
counter is necessary because the supplied accounting functions may depend
on the stage as well as on the history.

The update increments the counter and installs the selected partial choice
at the host `⟨t, ht⟩` when `t < n`; outside the horizon its history component
is unchanged. The adaptive theorem invokes the update assumptions only
inside the horizon. Clock equality converts the source theorem's state-based
potential and accounting expressions into the intended stage-based ones.

Availability is required only at a valid history whose potential is at most
the initial potential. It supplies a nonempty finite pool, nonnegative
allowances, increments in `[0,W]`, and the exact unnormalized mean premise.
Local choice correctness and accounting apply to every member of the pool
at a valid history, as required by the checked adaptive theorem's update
premise. None of these inputs assumes a completed history or a final
embedding.

## Remaining H2 instantiation

The structural finite induction is supplied here. The H2 application still
must instantiate the tests, concrete history loads, finite matching pools,
allowances, and increments and discharge the three displayed interfaces:

- matching availability under the maintained potential bound;
- current-host choice coverage, legality, injectivity, and same-guest
  freshness;
- exact load and credit recurrences.

The frozen-test history identities give zero future increments at `u ≥ v`;
the matching-damage and credit lemmas supply the finite means and budgets.
For a current host, the assigned-domain invariant itself implies that its
old tokens are unassigned, which is the premise needed by the exact frozen
row/cardinality update. No H2 closure is claimed before those actual source
interfaces are instantiated.

The literal guards expand the entire `ValidHistory` predicate at every
premise and conclusion, the pointwise assignment update, and the finite
exponential potential. There is no opaque validity alias concealing a
completed-assignment premise.

## Revision 3: actual final-guard repair

Run `46365944251` produced clean reports for all four new source declarations
and the first three literal guards. The final guard alone failed because
simplification did not unfold the partially applied `assignHost` in the
returned schedule's step equality. Its repaired proof now establishes the
assignment function's literal form pointwise, with explicit host-equality
cases, and transports the source conclusion using that equality. All source
bytes and all four literal statement headers are unchanged. The actual diff
and binding are in `REPAIR_FROM_46365944251.{diff,json}`. The repaired final
guard still requires independent review and an actual compiler rerun.
