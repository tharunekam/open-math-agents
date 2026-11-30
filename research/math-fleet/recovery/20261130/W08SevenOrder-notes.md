# W08 seven-label order certificate

## Status and exact scope

**The exact Lean source passed the hosted kernel check in run 46373611706.**
All six requested axiom reports passed. This packet preserves the checked
finite order theorem, its deterministic generator, and the exact
same-repository decision tree. It does not establish geometric normalization,
a conic obstruction, a rainbow theorem for points, or an accepted catalogue
contribution. The overall three-module batch failed because the separate
ConicOrder module failed; the two successful modules retain their individual
verified results.

The useful final statement has only two scalar order hypotheses. It concludes
that five strictly ordered labels among seven have ten pairwise distinct
triple values. The intermediate contradiction from five possible ties is
proved inside the module; that contradiction is not an assumption of the
final theorem.

All work is within `tharunekam/open-math-agents`. No active worker source,
lease, control file, frozen recovery module, or remote branch was changed.

## Frozen inputs and checked output

The exact checkpoint is
`4a70269a65ca7e854b93d099f917d0bc956a30c7`.

- Mathematical source:
  `research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md`,
  Git blob `cb0f83081cbb4777e828a545c96b1a740669f117`.
- Decision tree:
  `research/erdos827-continuation/round3/geometry/SEVEN_CASES.json`,
  Git blob `11d0c09dd327603335807f32e00eafa9f565abf7`.
- Original Python replay:
  `research/erdos827-continuation/round3/geometry/verify_seven.py`,
  Git blob `608dd51f342f5bcef8d331e628540dd11032a04a`.

The coordinator materialized the exact tree as
`W08SevenOrder-certificate.json`: 755 bytes, SHA256
`1da42f62e7096fc99f6c1404f9be5ee4190d8d0e8606fc860799681c0574e422`.
This file was read without modification.

The checked generated source is `W08SevenOrder.lean`: 134704 bytes, SHA256
`18a5b7a621e7a5653017fa91dc60f0599db5686c59a69a9e9d46df478334b2ae`.

The new deterministic generator is `hosted/generate_seven_order.py`:
19529 bytes, SHA256
`62447185c973d3eb68a9864641aabf6ae03b398e6a029d01baf8cc90f708af94`.
It uses only the Python standard library. Its only writable output is the
new `W08SevenOrder.lean` file in this recovery directory.

The intended hosted environment is the existing recovery pin:

- Lean 4.33.1, toolchain commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- The module imports only `Mathlib` and imports no draft geometry module or
  catalogue target.

The checkpoint review mentions a separately preserved
`SevenOrderRainbow.lean` and `make_seven_proof.py`. Those files were not in
the checkpoint's 23-file allowlist and bounded exact-name searches on this
fork's default branch returned no matches. No bytes of those claimed files
were used here. A recursive-tree request failed, so this is not an exhaustive
claim about every remote branch.

## Exact finite model

The original certificate labels are 1 through 7. The Lean model uses
`Fin 7`, with values 0 through 6. For an arbitrary function
`r : Nat → Real`, define

```lean
Value r a b c = r (2 ^ a.val + 2 ^ b.val + 2 ^ c.val)
```

For three distinct labels the index is the corresponding three-bit mask.
There are exactly 35 such masks. Concrete applications in the finite proof
reduce to literal indices such as `r 19` and `r 35`. The values of `r` at
other natural numbers play no role.

`CoordinateOrder r` states strict increase between sorted triples that are
coordinatewise ordered and differ in at least one coordinate. It includes
the strict-order hypotheses within each triple, the three coordinatewise
weak inequalities, and an explicit disjunction witnessing a strict increase.

`SingleCrossing r` uses four strictly ordered labels `i < j < k < l`, an
apex `a` outside those four, and another label `b` outside those four. If

```lean
Value r a i l = Value r a j k
```

then

```lean
b < a → Value r b j k < Value r b i l
a < b → Value r b i l < Value r b j k
```

All eight exclusions from the four labels are explicit. No exclusion
`a ≠ b` is needed as an extra premise: each nonvacuous conclusion already
has one of the strict orders between `a` and `b`. These are exactly the
switch orientations in the reviewed checkpoint.

Neither hypothesis says that five labels with distinct values exist, and
neither assumes a geometric conclusion. The independent scalar work in
`W08ConicOrder.lean` is intended to supply these inequalities after its own
compilation and the separate indexing/order bridge.

## Public theorem interfaces

### `not_all_candidate_choices`

For every ordered five-tuple `a < b < c < d < e`, the five potentially
incomparable comparisons are:

| Common apex | Candidate equality |
|---|---|
| `a` | `abe = acd` |
| `b` | `abe = bcd` |
| `c` | `ace = bcd` |
| `d` | `ade = bcd` |
| `e` | `ade = bce` |

Here each three-letter expression abbreviates the corresponding `Value`.
`AllCandidateChoices r` says that at least one of these equalities holds
for every ordered five-tuple.

The first theorem proves

```lean
CoordinateOrder r → SingleCrossing r → ¬ AllCandidateChoices r
```

by replaying every branch of the exact pinned tree.

### `five_nodup_of_no_candidate`

For any particular ordered five-tuple, coordinate order and the negations
of those five candidate equalities imply that the following ten-entry list
has no duplicates:

```text
abc, abd, abe, acd, ace, ade, bcd, bce, bde, cde
```

The generator verifies that the remaining 40 of the 45 unordered pairs are
coordinatewise comparable. The Lean proof explicitly derives all 40 strict
inequalities. It then uses `ne_of_lt`,
`List.not_mem_cons_of_ne_of_not_mem`, and `List.nodup_cons` to construct the
list proof. It does not ask a simplifier to rediscover the classification.

The exact supporting List API was read at the pinned Lean commit:

- `src/Init/Data/List/Lemmas.lean`, blob
  `519a54b75079a3acb036a212f7303f8d497ecba1`, contains the membership and
  nonmembership constructors, including
  `not_mem_cons_of_ne_of_not_mem`.
- `src/Init/Data/List/Pairwise.lean`, blob
  `b5c871145893536bb158d5d18de06fedb5ac1fb8`, contains `nodup_cons` and
  `nodup_nil` with the used signatures.

### `exists_five_nodup`

The final theorem states:

```lean
theorem exists_five_nodup (r : Nat → Real)
    (hcoord : CoordinateOrder r) (hcross : SingleCrossing r) :
    ∃ a b c d e : Fin 7,
      a < b ∧ b < c ∧ c < d ∧ d < e ∧
      (TenValues r a b c d e).Nodup
```

Its proof argues by contradiction. If no such tuple exists, a tuple whose
five candidate equalities all fail would contradict
`five_nodup_of_no_candidate`. Thus every tuple has a candidate equality,
contradicting the first theorem. The candidate-disjunction hypothesis is
therefore discharged, rather than exposed as an assumption of this result.

## Replay and proof generation

The new generator verifies the certificate using a different method from
the checkpoint's equality-contraction/DAG implementation. It retains all
35 triple vertices. A selected equality adds directed edges in both
directions; coordinate and switch inequalities add strict directed edges.
For each strict edge it searches for a shortest directed return path.
Such a path produces a closed walk containing a strict edge.

Every internal node is checked against all five choices. A compatible
continuation must have a child in the JSON. An incompatible continuation
must not have a child. Nodes may not be visited twice, all JSON nodes must
be reached, and a five-set may not be retested along one branch.

The replay results are:

| Quantity | Value |
|---|---:|
| Distinct triple vertices | 35 |
| Available coordinate strict edges | 455 |
| Internal nodes | 42 |
| Strict-cycle leaves | 169 |
| Maximum tests on a branch | 8 |
| Coordinate edges used by the selected cycles | 44 |
| Switch consequences used | 93 |
| Two-edge cycles | 18 |
| Three-edge cycles | 130 |
| Four-edge cycles | 19 |
| Five-edge cycles | 2 |

For every leaf the Lean source contains an explicit `calc` chain. The first
step is strict. Subsequent steps use an actual strict inequality, a selected
equality, or its explicitly oriented `.symm`. The chain ends at its starting
value and is rejected by `lt_irrefl`. No invocation of `linarith`, a graph
decision tactic, native evaluation, or an imported unverified certificate
is needed by these leaf proofs.

The generator computes which base and switch facts are used by some selected
cycle and emits only those facts. This pruning changes no node, branch,
choice disjunction, or hypothesis of the original finite proof.

Concrete finite-label side conditions use ordinary `by decide`. These are
closed comparisons and disequalities of numerals in `Fin 7`, not the main
order theorem or any geometric claim. Their proof terms remain subject to
the same Lean kernel check as the explicit cycles.

## Independent source-byte audit already performed

After generation, a separate parser read the emitted Lean source without
using the generator's graph search. It checked:

- all 44 emitted coordinate facts against their actual six numerical labels;
- all 210 branch equalities against their actual five-way disjunctions;
- all 93 emitted switch facts against their actual apex, other label,
  ordered four labels, equality, and selected conjunction projection;
- all 169 emitted cycle chains, including every equality reversal, each
  intermediate value, existence of a strict step, and closure at the same
  numerical mask;
- every leaf's equality and switch references belong to that actual branch
  history, with the remaining references pointing to global coordinate facts;
- six root-qualified axiom-report commands;
- absence of admitted declarations, custom axiom declarations, unsafe
  declarations, and native decision proofs in the generated Lean source.

These were precompile source consistency checks. The subsequent hosted
compilation and its actual axiom reports are recorded separately below.

A separate agent read the definitions, both final wrapper proofs, all three
expanded guards, and sample switch/cycle instances. That bounded review found
no concrete statement, orientation, or guard blocker: the ten-entry list and
five incomparable pairs align, the other 40 pairs have the correct strict
direction, and the final contradiction supplies all five required inequalities.
This review did not claim a second full source replay or successful compilation.

From the repository root, the deterministic reproduction commands are:

```sh
python3 research/math-fleet/recovery/20261130/hosted/generate_seven_order.py --write
python3 research/math-fleet/recovery/20261130/hosted/generate_seven_order.py --check
```

The first command rewrites only this new module. The second checks the exact
certificate digest, reruns all branches, regenerates the source in memory,
and compares its bytes to the existing module. Both report the source hash
and finite counts, with `lean_compilation_claimed` explicitly false.

## Expanded guards and requested axiom reports

Three guards repeat the complete types without using `Value`,
`CoordinateOrder`, `SingleCrossing`, `AllCandidateChoices`, or `TenValues`
as abbreviations. Their indices are the actual sums of powers of two, and
their final list contains all ten actual triple expressions. The guards use
`_root_.Nat` for the value-function domain. There are no filter decision
instances at these statement boundaries.

The six requested reports are:

```text
W08SevenOrder.not_all_candidate_choices
W08SevenOrder.five_nodup_of_no_candidate
W08SevenOrder.exists_five_nodup
W08SevenOrderGuards.not_all_candidate_choices_explicit
W08SevenOrderGuards.five_nodup_of_no_candidate_explicit
W08SevenOrderGuards.exists_five_nodup_explicit
```

All six corresponding commands in the source are root-qualified. The actual
outputs and successful compiled object are recorded below.

## Actual hosted success: pass 16

The exact frozen source passed on its first hosted compilation in
[run 46373611706](https://github.com/tharunekam/open-math-agents/actions/runs/46373611706),
job `141700382925`, attempt 1, at review commit
`7547086510234841446f69ef8f507206fd49a025`.

| Evidence | Recorded value |
|---|---|
| Lean exit code | 0 |
| Elapsed compilation time | 15.355 seconds |
| Actual requested reports | 6, all present |
| Source SHA256 | `18a5b7a621e7a5653017fa91dc60f0599db5686c59a69a9e9d46df478334b2ae` |
| Fresh `.olean` SHA256 | `01e69b1907c1f28b6fc1b762fa7a651c10aab580179391cbfa0b524b8aa9a69d` |
| Actual log SHA256 | `b85355a41ae93811a02285faf4c87fb2ff81c0454c6a3ab847884832140e7ee0` |
| Artifact ID | `15355792473` |
| Artifact ZIP bytes | 379791 |
| Artifact ZIP SHA256 | `82e24e26ad1c74fab8eea3a9e2ed3ed12f7e027f58607050538d35db5dba7e09` |

Every actual SevenOrder theorem and guard report lists exactly
`propext`, `Classical.choice`, and `Quot.sound`. The coordinator independently
verified the artifact digest and exact source, log, output, run, request,
environment, and stage bindings. The author then read the extracted
`checks.json`, all six actual report lines, and the local receipt, and
independently recomputed the log digest. No local Lean rerun was performed.

The local receipt is
`/workspace/scratch/3b90df537f4e/w08-hosted-evidence/run-46373611706/RECEIPT.json`;
the actual logs and frozen sources are in its sibling `extracted` directory.
The overall receipt remains `failed_or_incomplete` because ConicOrder failed.
This successful finite helper closes no catalogue obligation by itself.

The source and generator retain their original precompile status comments
to preserve the exact successful bytes. Those comments are historical;
the actual status of this exact source is the kernel success recorded here.
The generator's own `lean_compilation_claimed: false` output continues to
mean that regeneration alone makes no compiler claim.

## Remaining geometric integration

This finite theorem is a reusable order component. It does not yet provide
the following links:

1. Assigning the actual normalized squared-radius expression to the 35 mask
   indices consistently with the geometric labels.
2. Deriving all coordinate comparisons from positive four-parameter
   products, including permutations of the symmetric radius expression.
3. Instantiating the exact crossing hypothesis with the independently
   proposed scalar conic-order theorem.
4. Transporting distinct normalized squared radii back to actual radii and
   to the original five-point geometry predicate.
5. The middle-four-sum and general-position steps that turn the seven-label
   theorem into the ordinary conic cap of 18 points.

These are explicit remaining obligations. The present packet does not
replace any of them by an added geometric axiom or an assumed conic cap.
