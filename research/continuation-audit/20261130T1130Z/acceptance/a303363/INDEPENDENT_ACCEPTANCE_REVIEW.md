# Independent A303363 finite-proof acceptance review

**PASS for the exact source, finite arithmetic, and recorded official acceptance.** The accepted proof is also present in a confirmed merge on main. The captured PR metadata is inconsistent with that Git history, so publication bookkeeping is not described as reconciled.

## Exact mathematical result

The registered reduction defines H1 as

\[
\forall n\in\mathbb N,\quad n\le41\Longrightarrow(1<n\Longrightarrow a(n)>0).
\]

Thus the effective range is exactly **2 through 41, inclusive**. The registered sequence counts natural-number quadruples \((x,y,c,d)\) satisfying

\[
x\le y,\qquad c\le d,\qquad 2\mid c,\qquad
n=\frac{x(x+1)}2+\frac{y(y+1)}2+2^c+2^d.
\]

The smaller exponent must be even; the larger exponent may be odd, and both exponents may be zero. The finite set uses the bounds \(x,y\le\lfloor\sqrt{2n}\rfloor\) and \(c,d\le\lfloor\log_2 n\rfloor\). The existing H2 is the separate obligation for \(n>41\). No unrestricted positivity result follows from H1 alone. See the immutable [registered statement](https://github.com/tharunekam/open-math-agents/blob/c820fd0ac5fa3f7510c8fadf815681bc9673e090/statements/oeis-a303363.lean) and [registered reduction](https://github.com/tharunekam/open-math-agents/blob/c820fd0ac5fa3f7510c8fadf815681bc9673e090/reductions/oeis-a303363.R1.lean).

The proof lists one tuple for each of the 40 effective indices. A kernel `decide` verifies the finite witness predicate on `Fin 40`. For an arbitrary H1 input, `n - 2` supplies the corresponding `Fin 40` index; the assumptions give both the index bound and `j.val + 2 = n`. There is no missing endpoint or use of the default witness outside the verified range.

The membership argument derives the exact search bounds from the witness inequalities: `y*y ≤ 2*n` gives `y ≤ sqrt(2*n)`, and `2^d ≤ n` gives `d ≤ Nat.log 2 n`. The order assumptions give the corresponding bounds for `x` and `c`. The tuple therefore belongs to the actual imported filtered product, whose positive cardinality is the target conclusion. This reasoning uses the registered count, without replacing it with a different search or a weaker representation condition.

An independent Python integer calculation parsed all 40 source tuples and checked every order, parity, equality and range condition. Separately enumerating the exact bounded definition yielded **249 representations across the 40 indices**, with one at 2 and nine at 41. Every count is positive. The row-by-row output is in `INDEPENDENT_ACCEPTANCE_REVIEW.json`.

## Source and official-record identity

The clean proof commit is `c820fd0ac5fa3f7510c8fadf815681bc9673e090`, whose sole parent is `15704bd6f3154f8b74e440a678d15c0477c3efdf`. Independent Git metadata and comparison show one added path: `proofs/oeis-a303363.R1.H1.lean`, 86 lines and 2,564 bytes. Its identities are:

| Item | Identity |
| --- | --- |
| Proof Git blob | `ca0b9063b460d0c9afbf21142ef6223b28dc3490` |
| Proof SHA-256 | `c7afcb6ec928471f344a5506276c4307156e8809774fcb3a314c4a7212fcd63d` |
| Actual proof plus captured footer SHA-256 | `916e78748395382e299e97fbde7334c331da850c470d93a2c2080a0f0e9ebee4` |
| Official verdict SHA-256 | `3a2b3b6560f311a83eba2706fac8dc4e1e51669f78aa380ac960fb95b3e234c2` |

The preserved 93-byte checker footer contains the exact-root guard:

```lean
example : _root_.OMA.R_oeis_a303363_R1.H1 := _root_.OMA.solution
#print axioms OMA.solution
```

Concatenating the fetched proof bytes with the fetched footer reproduces the recorded checked-input hash exactly. The official receipt records exit zero and verdict `accepted`; the actual compiler-output file reports exactly `propext`, `Classical.choice`, and `Quot.sound`. The verdict names the exact proof file, theorem, imported module, prerequisite reduction and H1 target. All five artifact hashes in the pre-existing clean-head review match the fetched bytes, including the original run receipt, now named `OFFICIAL-RECEIPT.json`.

The checker was recorded as running at `a2e84e16313577c6f3c368337a65aff55477d991`. Independent nonrecursive Git tree reads show the `tools`, `data`, `statements` and `reductions` subtrees are identical between that revision and the clean proof's parent. The two checker/linter blobs, four catalog blobs and two registered-import blobs match the recorded pins. This review did not download the large catalog files or rerun Lean. It independently checked the recorded acceptance's source binding and finite arithmetic; the runtime duration and kernel execution remain the worker's preserved official-run evidence. [Official receipt](https://github.com/tharunekam/open-math-agents/blob/c49ddeeea09c4f50ebd29898edc28058efd2bd66/research/math-fleet/workers/w05/runs/20261130T1107Z-a303363/OFFICIAL-RECEIPT.json) · [Official verdict](https://github.com/tharunekam/open-math-agents/blob/c49ddeeea09c4f50ebd29898edc28058efd2bd66/research/math-fleet/workers/w05/runs/20261130T1107Z-a303363/verdict.json).

## Publication status at the captured observation

The worker research ref remains `c49ddeeea09c4f50ebd29898edc28058efd2bd66`. Its state, last updated at `11:08:26Z`, records official acceptance and no PR yet. That publication portion is stale: [PR #126](https://github.com/tharunekam/open-math-agents/pull/126) was created at `11:12:24Z`, with the exact accepted clean commit as its head.

Git integration is independently confirmed. The observed main ref is `0359fcdc807047ee0eda3b5c83418506e3ac8874`. This immutable commit has parents `cf2c0f4d6dd3b92818d39e18fb116f3f87254884` and the accepted clean commit `c820fd0ac5fa3f7510c8fadf815681bc9673e090`, and its message identifies the merge of PR #126. Its timestamp is `11:17:00Z`. The accepted clean commit is an ancestor, and fetching the proof at this exact main commit returns the same accepted blob and bytes. [Integration commit](https://github.com/tharunekam/open-math-agents/commit/0359fcdc807047ee0eda3b5c83418506e3ac8874).

However, both the PR-info read and a direct `/pulls/126` API read still report `state: open`, `merged: false`, and `merged_at: null` at the observation captured at **2026-11-30 11:27:09 UTC**. The two facts are retained separately: the proof is integrated in Git history, while the API's PR status is not reconciled. This review does not speculate about the reason for the inconsistency and does not report that GitHub has marked PR #126 merged.

The owner and original full coordinator retain publication and status-reconciliation responsibility. No duplicate submission, remote ref update, lease operation, request mutation, or checker invocation was performed here. The next task for this exact target is the owner's durable status/acceptance follow-through, not additional proof construction for the already completed H1.

## Portable replay

Run from any current directory:

```sh
python3 /path/to/a303363/independent_a303363_review.py
```

The script uses only the Python standard library, reads the adjacent frozen `sources` directory, verifies its source manifest and Git blob identities, replays the ordinary integer checks, and emits a deterministic receipt. `--receipt /path/to/new-result.json` writes a new receipt. It does not access the network, import author code, invoke Lean or modify any repository.

The live-status claims are explicitly observations of the saved API snapshots; replaying them later does not refresh GitHub status. Previously frozen research and repair evidence remain unchanged.
