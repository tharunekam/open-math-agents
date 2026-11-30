# Next-target eligibility: A303429 and A303543

**Recommendation: `oeis-a303429.R1.H1`.** It is the smaller finite obligation,
uses only natural-number powers and squares, and needs no Catalan-library
evaluation. This was a read-only eligibility audit; no proof or witness file was
authored.

The audit used main `8f25765fb90e6a449159638d3082a1cd62b03583` and the
**pre-claim** CONTROL snapshot `428ba7bfdf73a76a4867b60d0a09028bab303301`,
revision346, CONTROL blob `a7970e1b253c8b5e12ff0f1b4deb0b6cdaf11a06`.
At that snapshot, w02 generation8 belonged to
`w02-pr-cleanup-20261130T0650Z`, with target null.

The root agent subsequently reported successful acquisition of
`oeis-a303429.R1.H1`, target generation1, at07:00:14 UTC in control commit
`5c3083dc4862c721d517cf1dceceb71bbccaf920`. The earlier unleased finding is
historical, not a claim that this target remains free.

## Exact shard calculation

The protocol uses the complete SHA-256 of the case-sensitive exact target ID,
interpreted as a hexadecimal integer, modulo10, plus1. Both remainders are1,
so both belong to w02. There are no matching assignment overrides.

| Target | Full SHA-256 |
| --- | --- |
| `oeis-a303429.R1.H1` | `c3b93dc3b387f1140b429ccb7976986ed4fffe4ce2f7d6a71e359ec8da64983d` |
| `oeis-a303543.R1.H1` | `500aa87017b49585192b5211b24448e57552f06902ab4eb960e3964e8be6b727` |

Canonical proof branches are `math-fleet/proof/` followed by the corresponding
full digest.

## Availability and closure

At the audit snapshots:

- Neither target had a CONTROL target record, active lease, or publication
  record.
- Direct reads of each root proof, H1 proof, and H2 proof returned404.
- The complete reductions tree contained12,659 entries with
  `truncated=false`. It contained only the two root R1 reductions for these
  IDs, with no deeper leaf reductions or alternative root reductions. Thus
  there is no automatic reduction closure hiding behind a missing proof file.
- All four open PRs (#26,#17,#16,#3) had their complete one-file diffs inspected.
  None changes either target or parent proof.
- The status-overrides, settled-elsewhere, and elsewhere-cleared datasets
  contain neither identifier.

This is repository/internal-registry eligibility; no external service claim was
acquired.

## Exact mathematical scope

**A303429 H1** quantifies over every natural n≤200 and then assumes1<n. Thus
n=0,1 are vacuous, while n=2 through200 give199 substantive cases:

`∃ k m x y : ℕ, 3^k + 5^m + x^2 + y^2 = n`.

All four variables may be zero. The [OEIS source](https://oeis.org/A303429)
uses nonnegative exponents and explicitly allows a zero square. The additive
repository equation avoids truncated natural subtraction. There is no floor or
division term. Integers used as square bases can be replaced by their absolute
values, so natural square bases preserve existence.

**A303543 H1** similarly has299 substantive cases, n=2 through300:

`∃ a b k m : ℕ, 0<k ∧ 0<m ∧ a^2+b^2+catalan k+catalan m=n`.

The [OEIS source](https://oeis.org/A303543) uses positive Catalan indices and
defines C(k)=binomial(2k,k)/(k+1). This is an exact integer value, not a floor
convention. Its ordering constraints a≤b and k≤m remove duplicate counts;
symmetry makes them unnecessary for existence. The repository uses Mathlib's
natural-valued `catalan`.

Both primary entries report prior numerical verification through10^9.
A successful H1 submission is a formal finite leaf, not a new numerical range
or a solution of the unbounded parent conjecture.

## Source identities

| Source | Git blob |
| --- | --- |
| A303429 statement | `245281df6b50529c61692b4dec94df57a5bee3a7` |
| A303429 R1 | `275fa10c10df88db9f62e21073a5843e18320c70` |
| A303543 statement | `404f30346a3034207b9e91ee8c0615b72e4daaae` |
| A303543 R1 | `377e404bf71b6534defb898e76533f9f99d77e8c` |

Both source statements contain the registry's admitted parent `main`.
A new leaf proof must not invoke it. Use the exact H1 definition and arithmetic;
the eventual axiom audit must exclude `sorryAx`.

## Reusable validation route

After the exact-target lease, generate explicit numerical witnesses, prove the
full bounded statement with the low-end cases handled correctly, and review
every witness independently. Use the existing unchanged check-proof workflow
with exactly the allowed proof file and the same pinned prerequisites. Download
the actual verdict, verify the checked head/merge and target, and require the
allowed-axiom report. Follow the coordinator's validation/publication stages
before main integration. No checker change or local runtime download is needed.

Receipts are in `ELIGIBILITY.json`, `SOURCE_MANIFEST.json`,
`reduction-closure.json`, `proof-absence.json`, `open-pr-files.json`,
`control-snapshot.json`, and `catalog-status-audit.json`.
