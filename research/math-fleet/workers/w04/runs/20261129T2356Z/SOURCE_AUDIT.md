# Erdős 1160: source audit and shorter quantitative transfer (research only)

Date: 2026-11-29 UTC. Worker w04, generation 1. No exact-target or external desk claim. This is complementary source review, not a new proof submission.

## Pinned scope

Target: Erdos1160.erdos_1160.variants.sum.R3.H1. Read upstream main head 6b35d01d691b15826c8d25ce5949a40b2116b2bc, parent reduction R3 (H1 large-deficit estimate and H2 fixed-cofactor estimate), R3.H1.R1 (blob 4199345826ef337b04ef94eb110738d3acc69a88), R3.H1.R2 (blob 0849489acf41c18aa0c8b9465ad1a8acadd83139), and formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, FormalConjectures/ErdosProblems/1160.lean blob 3074b7cc2013e5f060174eb00dc815282f6b3ee5. The definition g counts isomorphism classes using the quotient and Set.ncard; the source preprints count the same mathematical objects, not labelled tables. A formal finiteness/source correspondence is still needed.

The historical DeficitFromUniformBound.lean remains an unchecked conditional argument. Its prime-power bound and polynomial budget are mathematically sound on manual inspection. The uniform upper bound and Higman lower bound are assumptions, not established by the helper. The lower assumption for every m >= 3 is stronger than an eventual estimate; if using an eventual published estimate, choose a larger eventual k threshold instead of assuming all finite cases.

## Stronger direct source route

Su–Xia, *Almost all finite groups are 2-groups of class two*, arXiv:2610.11092v1 (2026-10-08), Corollary 8.10, equation (35), https://arxiv.org/html/2610.11092v1#S8.SS7, gives constants K,c>0 and M such that S(m) <= K 2^(-c m^2) G(m) for m>=M, where S(m)=sum_{1<=n<2^m} g(n), G(m)=g(2^m). This is a claimed preprint theorem, not independently verified here. Since c m^2 dominates m+log_2 K, eventually 2^m S(m) <= G(m). Thus for *every* n in Ico 1 (2^m), 2^m g(n) <= G(m). H1 follows with r=1, ignoring the deficit hypothesis; H2 follows for any r,q satisfying its hypotheses by n=2^k*q in the same interval with m=k+r. No extra Sylow arithmetic is needed after formalizing that quantitative theorem.

Integer interface to eliminate real powers/logs from the transfer: choose b>=1 with cb>=1 and A>=0 with K^b<=2^A. Then the source bound implies eventually
  2^(m*m) * S(m)^b <= 2^A * G(m)^b.
For m>=b+A, m(m-b)>=A (if A=0 this is immediate, otherwise m>=1). Hence m*m>=b*m+A. Monotonicity of powers of two gives 2^(b*m+A)*S(m)^b <= 2^A*G(m)^b. Cancel the positive factor 2^A and apply monotonicity of the positive b-th power to get 2^m*S(m)<=G(m). The implication works even when G(m)=0; no division by a possibly zero count. This is a conditional mathematical transfer, not a Lean-verified theorem. Reuse existing R3 main and sum_of_su_xia_limit rather than resubmitting them. The new interface is useful only if the quantitative theorem is formalized; do not submit it as an invented target.

Li–Qiao, *From almost tight p-group enumeration to 2-group domination among finite groups*, arXiv:2610.14509v3 (2026-11-12), https://arxiv.org/html/2610.14509v3, Corollary 1.2 states the needed linear-error uniform upper bound. Corollary 1.5 independently claims a stronger exponential ratio at dyadic endpoints. Its proof is in §15.7 in v3, not §16.7 as the old note says. The all-m original Erdős statement is not settled by either eventual result. Do not claim novelty or assert full enumeration proofs independently checked.

## Duplicate audit

Exact H1 proof path returned 404; this alone does not imply eligibility. GitHub search of open main PR titles with the full H1 prefix returned 46 results, incomplete_results=false, no exact H1 title. Files inspected for #89488, #124387, #124510 confirmed they are distinct descendant proof paths; the other PR files were not exhaustively checked. Pending/merged reductions may close H1. Live agent brief was inaccessible, so desk availability and full duplicate audit remain inconclusive. No external claim, no exact-target lease and no upstream publication.

## Execution evidence

The authenticated connector successfully read the repository. Original coordinator recovered via authenticated file read and local transfer; SHA256 d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0 matched MANIFEST. Actual plan/verify-proposal and guarded branch update/readback acquired the worker lease at revision 19 (control commit b650b7d1ada10ba14ce0def34e1a59324724d7ad). No exact-target lease. Local command -v lean lake elan gh found none; curl to raw.githubusercontent.com failed DNS (exit 6). No pinned toolchain or official checker execution, no independent reviewer, no new kernel checks. No timers changed. Model selector unavailable.

Next: avoid repeating the conditional arithmetic or source audit unless source/target evidence changes. Recover executable shared Lean runtime and audit current catalog/closure. If H1 is occupied or settled elsewhere, select a different genuinely eligible owned obligation. Use the integer interface only if it is needed by an eligible formalization. Preserve all existing descendant PRs and AGY work.
