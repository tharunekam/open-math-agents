# Independent review: regular matching pool helper

**Verdict: PASS for the exact research helper bundle.** This is an independent mathematical, source-fidelity, kernel and axiom review by `/root/eligibility`, who did not author the reviewed proof. `RegularDecomposition` was authored by `/root/hall_review`; `MatchingPool` and `RegularPoolBridge` by `/root`.

This verdict does not complete any catalog obligation. The occupied Erdős 743 H2 target, the global guest-colored schedule and the tree-packing conclusion remain unresolved. No official checker, submission, or acceptance is claimed.

## Exact artifacts and integrity

| Artifact | SHA256 |
|---|---|
| `continuation/RegularMatchingPool.lean` | `497b20066cb94547d7c55fcd427398f880141223c870378ae6d81c2805fdfaa8` |
| `continuation/RegularMatchingPoolAudit.lean` | `e484c1dafcb533dfc961c10f6b772e144b968abfe01e8bb9d3d2e41a6b64c6b0` |
| `continuation/RegularPoolGuard.lean` | `a64fccd5e896f697eb7ec066311b6056ab9ce350d2a813f81a6177574aa004e5` |
| `continuation/bundle-manifest.json` | `56271ee14c4266e259fc08588f11ac29fcf2f2e524ece97fff6c5afdd084fe55` |

All three component hashes match the manifest. I independently reconstructed the bundle by hoisting and deduplicating import lines, retaining all other component bytes and inserting one separating newline. The reconstruction equals the bundle byte for byte. The audit is exactly the bundle, one newline, and the guard file; it therefore checks the entire unchanged proof, not a separately reconstructed theorem.

I recomputed the frozen hashes before and after the independent compiler invocation. They match the hashes supplied for review.

## Independent Lean run

Actual command:

```sh
python verification/run_check.py continuation/RegularMatchingPoolAudit.lean independent-regular-pool-audit
```

The inspected wrapper ran:

```sh
bash /workspace/scratch/5cdebe249a4b/live/runtime_lock.sh shared \
  /workspace/scratch/5cdebe249a4b/runtime-lean-4.33.1 -- \
  bash /workspace/scratch/5cdebe249a4b/runtime-lean-check.sh \
  /workspace/scratch/5cdebe249a4b/continuation/RegularMatchingPoolAudit.lean
```

The final wrapper changes to the pinned Mathlib checkout and invokes `lake env lean` on the isolated absolute proof path. It does not run `lake build`, bootstrap, cache download or the official checker. The entire invocation holds the common shared runtime lock.

- Started: `2026-11-30T00:37:56.061493+00:00`.
- Completed: `2026-11-30T00:37:59.437553+00:00`.
- **Exit code: 0.**
- Log: `verification/independent-regular-pool-audit.log`.
- Log SHA256: `348438eb23e4691a5c5b16f5b79a62a6284a18cffb349977511a92febb11eb25`.
- Machine command/result record: `verification/independent-regular-pool-audit.json`.

There are two harmless style warnings: a suggested `let` in place of `letI`, and an unused `[Fintype X]` section parameter in `decomposition_covers`. Neither is a proof error. No proof edits or runtime cache/build mutations were made in this review.

## Pins and imports

An independent `lean --version` invocation under the same shared lock reports Lean **4.33.1**, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, release build. The compiler binary SHA256 is `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`.

The Mathlib checkout reports HEAD **`0df444a360eaa60ab8c11dca51a86af692955474`**, and `lean-toolchain` says `leanprover/lean4:v4.33.1`. A read-only Git diff against HEAD found no changes in any of the five explicitly imported source files, `lean-toolchain`, or `lake-manifest.json`.

The explicit imports are `Mathlib.Combinatorics.Hall.Finite`, `Mathlib.Combinatorics.Enumerative.DoubleCounting`, `Mathlib.Data.Fintype.EquivFin`, `Mathlib.Data.Fin.Basic`, and `Mathlib.Data.Real.Basic`. I inspected the pinned statements of the three central library lemmas: the finite Hall equivalence, the incidence double-counting inequality, and conversion from injection plus equal finite cardinalities to bijection.

This helper audit imports no formal-conjectures target and runs no official checker. Its statement guard establishes fidelity to the explicit helper statement, not to the catalog H2 statement.

## Mathematical review

### Full Hall condition

`FleetRegular.regular_hall` fixes an arbitrary finite subset `S` of the left type and sets `T=N(S)` to the union of all its neighbors. It proves that for every `x∈S`, the row inside `T` is exactly the original row and has size `k`. For every `y∈T`, the incident vertices inside `S` form a subset of the full column, so there are at most `k` of them. The pinned double-counting lemma therefore gives `|S|k≤|T|k`. Cancellation uses the explicit hypothesis `0<k`.

This proves Hall's inequality for **every** finite subset, including the empty subset. It does not assume Hall's condition as a premise or check only special shapes of subsets. Since the relation is a predicate on `X×Y`, incidences count original ordered edges with capacity one.

### Perfect matching and residual regularity

`exists_perfect_matching` applies the full finite Hall theorem to obtain an injective legal map `X→Y`. The explicit equality of finite cardinalities turns that injection into an equivalence. No surjectivity assumption is silently introduced.

At a successor stage, `exists_decomposition` removes the matching `f` by defining `R'(x,y) := R(x,y) ∧ y≠f(x)`. Each row is exactly its original row with the known member `f(x)` erased. Each column is exactly its original column with the known member `f.symm(y)` erased. The latter equality uses bijectivity; it is the necessary column argument, not an assumption that row deletion automatically preserves regularity. Both degrees decrease by exactly one.

The inductive residual matchings cannot use any edge of `f`, and the induction hypothesis prevents any two residual matchings from using the same edge. The final condition `σ i x = σ j x → i=j` is pointwise edge disjointness. No cloning or later projection can merge different selected edges into repeated original edges, because all equivalences are directly between the original vertex types.

### Coverage

`decomposition_covers` fixes a row `x`. The `k` values `σ i x` are distinct by the edge-disjointness premise, so their image has exactly `k` elements. Every value belongs to the legal row, which also has `k` elements. Subset plus equal cardinality yields equality of the two finite sets. Thus each original relation edge occurs in some matching, and legality gives the converse. Together with pointwise disjointness, this is exact one-time coverage.

The existence theorem's return type alone lists legality and disjointness. Coverage is separately established by `decomposition_covers`; it should not be described as an additional field returned by `exists_decomposition`.

### Zero and empty cases

For `k=0`, the indexed decomposition is the empty `Fin 0` family. Row regularity forces every row to be empty, so the coverage theorem remains correct. The pool theorems intentionally require `k>0`, because they promise a nonempty pool and a meaningful uniform denominator.

If both vertex types are empty, positive `k` and the regularity assumptions can hold vacuously. There is just one equivalence between the empty types, so an indexed family may repeat that equivalence while its pointwise edge-disjointness condition remains vacuous. The indexed decomposition correctly permits this case. The pool theorem includes **`[Nonempty X]`**, which supplies a vertex at which equality of equivalences forces equality of indices. This assumption prevents the image from collapsing and justifies `P.card=k`. It is necessary for that general cardinality claim; it is not needed for the indexed empty-side theorem.

### Uniform finite pool

`matching_pool` takes the finite image of the indexed equivalences. Nonempty `X` and pointwise disjointness establish injectivity of the indexing map, hence exactly `k` distinct equivalences. Its filtered edge count is at most one. Dividing by the pool's exact cardinality gives the displayed bound `count/k≤1/k`. Nonemptiness follows from `k>0`.

This is the marginal bound for **uniform selection from the full finite pool**. It does not establish the same bound for arbitrary probability weights, a smaller surviving subpool, or an adaptively conditioned distribution. For example, concentrating all mass on one matching can give an edge marginal of 1 when `k>1`. No such stronger probability claim appears in the proved statement.

## Guard and axiom audit

The final guard restates all assumptions and all five conclusions, including `[Nonempty X]`, positive `k`, balance, both degree conditions, exact pool cardinality, nonemptiness, legality, edge sparsity and the uniform counting ratio. It invokes `_root_.FleetRegular.exists_matching_pool`, preventing a locally shadowed short name from satisfying the guard. The guard compiles with the exact embedded bundle.

All six exported helper results printed exactly the allowed axiom set:

```text
propext, Classical.choice, Quot.sound
```

These are `regular_hall`, `exists_perfect_matching`, `exists_decomposition`, `decomposition_covers`, `FleetMatchingPool.matching_pool`, and `exists_matching_pool`. The log contains no `sorryAx`.

Source inspection and a lexical scan found no `sorry`, `admit`, added axiom declaration, `native_decide`, `unsafe`, `implemented_by`, `extern`, macro, syntax, elaborator, initializer, `run_cmd`, or opaque declaration. The bundle and audit **do contain diagnostic `#print axioms` commands**. These are appropriate for these research/audit artifacts but are forbidden by the project's proof-file submission lint; the frozen bytes are therefore not an official submission artifact. A future exact proof file must meet that lint and be checked and reviewed at its own hash.

## Remaining scope

This bundle starts from an exactly regular balanced relation. It neither extracts that regular relation from near-regular cut assumptions nor integrates it into the full H2 schedule. The arbitrary legal-subpool interface, cross-round constraints, global guest-colored matching allocation, and resulting tree packing still require separate argument and formalization. The seed remains occupied, and no exact obligation or parent conjecture is closed by this helper review.

The companion JSON records the actual command, pins, hashes, individual axiom lists, independence, warnings and limitations. The review made no remote writes.
