# Independent review: A086811 even-index integrality

## Finding and exact scope

No statement-fidelity or hypothesis-discharge gap was found in the owner integration at **e4a884b2acd629840d40532801c87c9a497bd891**, in **tharunekam/open-math-agents**. The ordinary mathematical argument establishes that the literal rational expression is an integer for every even natural number \(n\ge2\) and every prime \(q>n\). Native run [46357410448](https://github.com/tharunekam/open-math-agents/actions/runs/46357410448) independently supplies successful compilation and axiom evidence for this exact source bundle.

This is a review of the **even-index integrality assertion**. It does not establish odd-index integrality, nonnegativity for general \(n\), or the complete catalogue conjunction. The official catalogue checker was not run. No priority or novelty assessment is made.

The initial snapshot was 1c1eb693d58b0d7c5a650ba638089fcf549235f4. The repaired snapshot is its direct child. Within the verification bundle, only SmallIndexTwo.lean and its manifest hash changed. The full source identities and evidence hashes accompany this review in EVEN_INDEX_REVIEW.json.

## Statement fidelity

The final declaration is:

    OMA.Research.A086811.scaledCyclotomic_is_int_of_even
      {n q : ℕ} (hn : 2 ≤ n) (he : Even n)
      (hq : q.Prime) (hnq : n < q) :
      ∃ z : ℤ, scaledCyclotomic n q = (z : ℚ)

Its rational expression is

\[
(n\,\operatorname{primorial}(n))
\sum_{d\mid n\operatorname{primorial}(n)}
\frac{[X^n]\Phi_d(X)+[X^n]\Phi_{dq}(X)}{2d}.
\]

I compared the definition with the pinned statements/oeis-a086811.lean definition of b. After expanding M n to n * primorial n and ignoring whitespace, the formula bodies match exactly. The coefficient ring is \(\mathbb Q\); the quotient is rational; the divisor set, prefactor, factor \(2d\), coefficient index \(n\), and cyclotomic index \(dq\) all agree. There is no flooring, truncated division, or altered summation domain.

The last anonymous example in [EvenGuards.lean](https://github.com/tharunekam/open-math-agents/blob/e4a884b2acd629840d40532801c87c9a497bd891/research/math-fleet/workers/w07/verification/EvenGuards.lean) writes that complete formula explicitly, with precisely n ≥ 2, Even n, q.Prime, and n < q, and directly applies the root-qualified final theorem. The guard module compiled successfully. The unfinished catalogue main theorem is neither imported nor used by the research bundle.

The final statement adds no numerator-parity, coefficient-parity, integrality, pairing, auxiliary-prime-existence, or sign assumption. Even n is the declared scope restriction. The intermediate even-numerator hypothesis is proved inside this integration before applying the existing rational normalization.

## Primorial and Bertrand conditions

For even \(n\ge4\), [PrimorialArithmetic.lean](https://github.com/tharunekam/open-math-agents/blob/e4a884b2acd629840d40532801c87c9a497bd891/research/math-fleet/workers/w07/verification/PrimorialArithmetic.lean) applies Bertrand to \(n/2\), obtaining a prime \(p\) with \(n/2<p\le n\). Since \(n/2\ge2\), \(p\ne2\), so \(p\) is odd. The endpoint \(p=n\) is impossible: an even prime \(n\ge4\) cannot exist. If \(p\mid n\), then \(p<n\) forces \(n\ge2p\), contradicting \(n<2p\). Thus \(p\nmid n\).

Consequently \(p\) divides the primorial, hence \(M=n\operatorname{primorial}(n)\), exactly once: primorial is squarefree, and n contributes no p factor. This supplies \(p\mid M\) and \(p^2\nmid M\). The source also proves \(M>0\), \(4\mid M\) from 2 dividing both n and its primorial, and \(q\nmid M\): a prime q > n divides neither positive n nor the primorial through n.

These are all the numerical conditions used by the reused coefficient/divisor pairing interface: M positive, 4 | M, p prime and odd, p | M, p² ∤ M, q prime, q ∤ M, n < 2p, and n < q. The owner passes them in the correct order to NumeratorParity.two_dvd_cyclotomic_numerator. That theorem yields evenness of the complete integer weighted numerator. The existing identity \(2b=N\) then gives an integer witness for b. No further arithmetic condition is left in the final signature.

Per the assignment, I reused the previously checked generic w10 components and did not repeat their proof audit. This review checks their concrete hypothesis discharge, coefficient-ring connection, and integration into the final statement.

## The n = 2 endpoint and the repair

The endpoint is symbolic for every prime q > 2, including q = 3. Here M = 4 and its divisors are 1, 2, 4. The coefficient pairs are respectively 1, 1, 0. Indeed, the degree-two coefficient of \(\Phi_q\) is 1; the reciprocal prefixes of \(\Phi_2=1+X\) and \(\Phi_4=1+X^2\) are \(1-X+X^2\) and \(1-X^2\). Prime expansion, truncated through degree two, therefore gives coefficients 1 in \(\Phi_{2q}\) and -1 in \(\Phi_{4q}\).

The weighted numerator is \(4\cdot1+2\cdot1+1\cdot0=6\), so \(b(2,q)=3\). The source proves this value and supplies the integer witness 3. All remaining even n ≥ 2 satisfy n ≥ 4, giving an exhaustive final case split.

At the initial commit, compilation stopped at degree-two coefficients of 1 and X that simp had not reduced. The child commit only adds Polynomial.coeff_one and Polynomial.coeff_X to those five simplification calls. I compared all eight SmallIndexTwo theorem signatures: every signature is unchanged. The final theorem, literal guards, primorial proof, and generic components are byte-identical across the repair.

## Native evidence and review boundary

The successful run is bound to repository tharunekam/open-math-agents, branch research/math-fleet/w07, push commit e4a884b2acd629840d40532801c87c9a497bd891, job 141644626965. Its report says kernel_checked_helpers, exit 0, and official_checker_run = false. All 17 source modules, including SmallIndexTwo, EvenIntegrality, and EvenGuards, and the separate AxiomAudit compiled with exit 0.

I independently parsed the raw axiom log: 114 unique reports match the 114 manifest targets exactly, with no missing or extra target. They match the JSON evidence. Every axiom set is contained in {propext, Classical.choice, Quot.sound}; the final theorem has exactly these three. The 114 targets include definitions and support declarations, not 114 new final theorems. Anonymous literal guards are covered by successful module compilation, while the final named theorem is explicitly axiom-audited.

The observed compiler is Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The run reused prebuilt dependency imports; this review does not attest a clean rebuild of those imports. I did not invoke a second local Lean run.

Manifest SHA256: 24379472803db0b6fb1e3318a855fa241b1912128c87e6c294ef58da44f59635. Artifact 15349485453 has the upload-reported ZIP SHA256 a7b3e68d6bb153c0061a4b37c2e67946039f621dfcb993c7a81445d752c1428b. The artifact archive was not independently downloaded; the review preserved the decoded job log and extracted report/audit bytes.

No repository mutation, source repair, CI rerun, target claim, or external-project refresh was performed for this review.
