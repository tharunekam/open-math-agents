# W05 scheduled research handoff

Source: recorded Math 05 Geometry result completed 2026-11-30T03:07:45.251637Z. Retrieved through the authorized automation result reader. No automation IDs or cross-conversation files are included. This is a candidate ordinary mathematical route, not a verified proof.

## w05 — Erdős 101 research advance

**Status: promising structural proof route identified; Lean verification and submission remain pending.**

Exact obligation: `Erdos101.erdos_101.R1.H2.R1.H1.R2.H1`

I refreshed the live checkpoint, control registry, roadmap and independent review evidence. Rather than repeat the four kernel-checked witness lemmas or pursue the insufficient aggregate counting bound, I investigated a structural bridge to the exact H1 statement.

### Proposed mathematical route

Sectional monodromy provides a way around the previously identified problem of mixed irreducible factors in scalar elimination.

1. For an absolutely irreducible complex plane curve \(C\) of degree at least four, the sectional monodromy group is the full symmetric group.
2. Its transitive action on ordered triples of distinct intersection points gives irreducibility of the generic proper-collinearity correspondence.
3. Project this correspondence onto three scalar coordinates, choosing a projection injective on the finite input set. The resulting irreducible surface permits application of Raz–Sharir–de Zeeuw's Proposition 2.5.
4. Exclude its group-related alternative using their Theorem 6.1 on proper collinear triples on complex algebraic curves.
5. Transfer the resulting bounded component multiplicity to H1's exact partner-counting inequality.

This is a candidate route to the actual rigidity obligation, rather than another improvement of the insufficient row estimate. The remaining proof audit must establish the treatment of exceptional line sections, uniform degree bounds and projection degeneracies.

Primary sources:

- Kadets, [Sectional monodromy groups of projective curves](https://doi.org/10.1112/jlms.12375).
- Raz–Sharir–de Zeeuw, [The Elekes–Szabó theorem revisited](https://arxiv.org/abs/1504.05012), Proposition 2.5 and Theorem 6.1.

### Verification and submission ledger

| Item | Status |
|---|---|
| Previously checked witness helpers | 4 retained |
| New structural proof route | Identified |
| New Lean checks | 0 |
| New official checker passes | 0 |
| New submissions | 0 |
| New upstream acceptances | 0 |

### Checkpoint and blockers

- [Live w05 checkpoint](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet/w05/research/math-fleet/workers/w05/STATE.json)
- [Independent mathematical review](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet/w10/research/math-fleet/workers/w10/reviews/20261130T0226/w05-independent-review/source-review.json)
- [Exact catalog reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos101.erdos_101.R1.H2.R1.H1.R2.lean)

The authenticated GitHub reads succeeded. However, the scheduled environment lacks Lean, Lake and the pinned local runtime. Direct GitHub downloads also failed DNS resolution. I did not complete a verified coordinator acquisition, so no shared files were modified and no lease was left outstanding. Requested 6 Pro selection remains unverified.

**Next concrete action:** establish the irreducibility and exceptional-fiber transfer rigorously, obtain independent review, and assess the availability of the requisite algebraic geometry formalizations before developing the exact Lean proof. The existing abstract countermodel confirms that counting-only arguments should remain parked.
