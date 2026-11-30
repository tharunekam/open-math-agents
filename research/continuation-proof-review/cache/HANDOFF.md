# Green14: cached row convolution candidate

This is an uncompiled optimization candidate for the existing four-bit search.
It preserves the canonical finite Green14 H1 statement, the search tree guidance,
the action validation checks, and all Lean proof bodies. It is not a proof of the
full H1, and no official acceptance is claimed. The initial hosted test should be
the existing cut-82 diagnostic, capped at 300 seconds.

## Exact input and output

The input is the previously successful optimized cut-82 source reconstructed from
the immutable w04 generator chain at commit
`a6c662a4ab4827faf6bb90d9157ebcaf84792472`:

- Source: `green14_repair/optimized-probe/Green15TimedSubtree.lean`.
- Bytes: 396,187.
- SHA256: `229b66c3166b56e5b767acf7245fe1a695badfc949843c4f01652243bf029402`.
- Actual baseline: [run 46358126333](https://github.com/tharunekam/open-math-agents/actions/runs/46358126333), job 141646898537, exit 0, 25.44 seconds, maximum RSS 9,957,644 KiB.

The transformer checks that entire input digest before making edits. It also
accepts the known full optimized source and the exact terminal-2044 source as
separate explicit input hashes; it does not accept arbitrary source text.

| Candidate | Bytes | SHA256 |
| --- | ---: | --- |
| Raw cut-82 candidate | 396,438 | `0bf3042c3e2d2eaa63227dd89f5b49c61c16393c3b38a953df437f8747cc0a39` |
| Baseline with diagnostic guards | 396,786 | `ff1796c3c4273fa48230e58eb1d1ba0039312c0cc7c958230279a79e4f107eeb` |
| Candidate with diagnostic guards | 397,037 | `ae307385b47337acea927f9a03cee9f0576cbc2707ca4940edae6c57ca314fef` |
| Raw terminal-2044 candidate | 170,545 | `fc44853be0b3805e55774069b79b1f1c2a8b14dc2d7bc025ba165d5d197fb54b` |

The terminal candidate is derived from the actual checked 170,294-byte source,
SHA256 `431cf41d2a49c014d4b383deba3405da85449ea1a325657a3af89aca225928e6`.
It has ten explicit coloring premises and is not the unconditional H1. It should
not consume a separate 20-minute hosted test until the smaller experiment shows
a useful outcome.

## What changes

The existing `selectRows` computes `s.candidates * kernel` for every visited
search state. Here `kernel` is a fixed 13,049-bit natural number and the candidate
mask has up to 869 bits. The candidate stores this product in an additional
`State.cachedCounts` field. `choose` computes the new product from the new
candidate mask; `erase` updates the product by subtracting a shifted kernel when
the erased point was present. `selectRows` then reads the stored value.

Writing `C = candidates`, `K = kernel`, and `q = 2^(4p)`, erasing point `p`
changes `C` to `C - q` if that bit is present and otherwise leaves it unchanged.
Consequently the cached product changes from `C*K` to `C*K - (K << 4p)` in the
first case. Because `q <= C` in that case, natural-number subtraction cannot
underflow. Initialization computes the product explicitly, and `choose` also
computes it explicitly. Induction over these transitions therefore gives the
same row counts and row choices as the original source.

This arithmetic argument explains the proposed optimization; it is not a claim
that the candidate Lean source has compiled. The search oracle's cache is not a
soundness assumption: the unchanged `rawAction` guards still validate every
claimed conflict and forced move against the actual candidate mask. The existing
soundness proofs ignore the cache field. A false or malformed guidance value
cannot replace a checked cut proof.

The transformer checks 28,558 erase arithmetic equalities over 131 masks and all
218 point positions. It separately reconstructs all kernel and rail digits. It
also checks that the complete interval from `HasRed` through the generic action
soundness proofs is byte-identical, and that the entire suffix from `fallback`
onward differs only by the ignored field in the initial compatibility witness.
These checks are Python checks, not kernel acceptance or performance evidence.

## Bounded execution and exact reports

The two guarded sources share the exact suffix in `cache-guards.lean.txt`.
The registered endpoint guard explicitly takes `CutEvidence`; it cannot be
mistaken for an unconditional solution. The second guard has exactly the source
type `Closed cutState82` and is proved by the actual checked `timedSubtree82`.
The expected four distinct complete axiom reports are:

1. `OMA.green15_diagnostic`.
2. `_private.<actual module>.<number>.OMA.W315Gap112.timedSubtree82`.
3. `OMA.Green14CacheReview.conditionalRegisteredTargetGuard`.
4. `OMA.W315Gap112.cachedFiniteSubtree82Guard`.

Accept the diagnostic only with compiler exit zero, no compiler errors, no
`sorryAx`, exactly those complete reports, and each report's axiom set contained
in `{propext, Classical.choice, Quot.sound}`. Preserve the actual compiler log,
time/resource output, source digest, runtime pins and process exit. A green
workflow alone is insufficient.

The existing diagnostic invocation is suitable:

```text
timeout 300 lake env lean -j1 -DElab.async=false -M10000 Green14CacheCandidate.lean
```

Do not add virtual-address-space caps: the earlier experiment established that
the added cap prevented Lean from creating an import-build thread. Keep the
existing immutable Lean/Mathlib and canonical import setup. Do not alter the
official checker, linter, options or target to accommodate this candidate.

The main remaining performance risk is that retaining cached products could
increase kernel normalization memory. The small source increase is only 251
bytes. Removing multiplication on blue branches is a source-level fact, but an
actual timing or memory improvement has not yet been measured. A same-run
baseline comparison would distinguish an improvement from runner variation.

## Why this route, rather than concatenating the complete modular certificate

All 215 actual modular cut compiles succeeded, but their recorded elapsed times
sum to 16,023.510 seconds. The authenticated generated sources total 75,726,798
bytes and contain 6,242 small checked chunks for 10,875,411 trace records.
Those measurements do not establish a one-file proof within the ordinary
512-KiB / 1,800-second submission gate. The compact original search source is
394,978 bytes, so reducing its repeated computation is the relevant next test.

The cached-convolution rewrite applies directly to the current canonical
four-bit terminal strategy. A plain one-bit state would instead require the
direct trace checker and does not apply to the existing row-count convolution.
