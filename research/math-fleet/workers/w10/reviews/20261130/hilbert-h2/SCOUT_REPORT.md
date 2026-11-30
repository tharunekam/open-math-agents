# Complete-target scout: durable exclusions

**Result:** No new unoccupied complete target was recommended. No claim, proof development, runtime mutation, commit, or PR was made. The subsequent Hilbert5 source audit is a separate review of an existing proof.

Current upstream checked: `51531c1d618695d52e3d60c38a18c2c987b7ea28`. Ownership snapshot: CONTROL revision32, updated2026-11-30T00:28:05.222367Z. w02 and w07 were leased. Refresh before any new assignment.

## Already proved

| Exact ID | Proof blob |
|---|---|
| `Erdos945.erdos_945.variants.equivalence` | `79b09335242952f94e725d37eef41709b751e3e7` |
| `Erdos770.erdos_770.variants.odd_h_unbounded` | `9b1c8d0f761ee5e6614c82a4a5f500b03fd6f9ba` |
| `Arxiv.2607.27197.maxwell_conjecture.variants.two_charges` | `bb39bd5e6852bcb6960df244041d496f4e83b27f` |
| `Erdos1114.erdos_1114.variants.rolle` | `fc0cf17dd87ce20560d96f9ca343659986f4daa3` |
| `Erdos1069.erdos_1069.variants.lattice` | `7c554c1673f3e4cc0f84c30ea9b715fa7c46f673` |
| `Erdos686.erdos_686.variants.square.R2.H1` | `b3e7783cf84afe358f968d13b8b4ecc750948fa4` |
| `Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R1.H1` | `4b5e839d0cbcb376b9ee3dc9e3bb4c9f27e36fce` |
| `Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.R1.H2.R1.H1` | `2a530c4e4c8574d196c29e62a9acae1eaab03d5b` |
| `Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1` | `b25090671f27165f18165da3fafcb268c2c5ede7` |

## Missing proof files that still must be excluded

**Erdos393.erdos_393.variants.infinitely_often_one.R1.H1 (w10).** Full statement: `(forall N, exists n >= N, exists y, y^2 = 4*n!+1) -> {n | f(n)=1}.Infinite`. The short route through y=2a+1 and n!=a(a+1) is already represented by open PRs [124228](https://github.com/lefttosolve2/open-math-agents/pull/124228) and [103752](https://github.com/lefttosolve2/open-math-agents/pull/103752). Both changed-file audits add exactly its proof path; blobs are `c7bc4d79791dd3bf177a154c9794b5cba28d075c` and `db0a89f3a45be527eef0a14f62971e7d35adfe15`.

**Erdos142.erdos_142.variants.lower.R31.H1.R1.H2.R2.H1 (w08).** Full statement: for N,r natural, r>0, and c:N->Fin r, there is a color t with `N <= card({x in [1,N] | c(x)=t})*r`. The H1 in the sibling R1 reduction has the identical statement. [PR120882](https://github.com/lefttosolve2/open-math-agents/pull/120882) adds that sibling proof (changed-file blob `692ec8a47a926ff2d6dc22db66a1c65b1164ba84`) and cites an older accepted color-fiber proof. Another namespace adaptation would violate the no-redundancy goal.

## Earlier exclusions retained

- oeis-a293715: already listed settled elsewhere, with no current eligibility exception observed.
- Erdős1171 mono_k, Erdős23 n1, and OeisA158110.a_1: already proved; earlier pending PRs were shortening work.
- A117547: existing whole-target proof under submission follow-through, not a fresh target.

## Closest useful existing partial

The w05 Erdős101 exact seed is `Erdos101.erdos_101.R1.H2.R1.H1.R2.H1`. Its four witness/cardinality lemmas are independently kernel checked at reviewed commit `28e289d6d33e9c4127cad5273422a58e3d131d31`, source SHA256 `bdfa8239996491fd014543ca07c04efd95d5b6bfeab27b49c3f192e05d893288`.

The next finite helper is the aggregate same-coordinate overlap bound `R(a,b) <= 24 P4(a) + 12 P4(b)`. Formalize the two case-record injections and multiplicity counts. Equal witnesses contribute at most12 per four-rich line through b; different witnesses at most24 per four-rich line through a. This does not finish the official H1, whose uniform exceptional-set/algebraic-rigidity conclusion remains missing. Do not label or submit this helper as a complete catalog solution.

Exact H1 absence was checked at the upstream head, but complete live/pending availability was not established. The suggestion is for existing helper continuation after a proper worker lease, not permission to claim H1.

## Selection limitation

The local checkout has only one proof file. Treating local missing files as live unfinished catalog obligations would repeatedly select already solved targets. Use current exact proof paths, exact PR changed files, and semantic deduplication. The live reduction tree has12,738 entries,217 beyond the local snapshot. A bounded fresh-reduction shortlist was inspected; no clean complete target emerged.
