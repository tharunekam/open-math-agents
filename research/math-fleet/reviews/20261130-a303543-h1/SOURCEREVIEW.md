# Independent mathematical review of OEIS A303543.R1.H1

**Pass.** PR 33 provides a correct certificate at every index of the finite leaf. The reviewed repository is tharunekam/open-math-agents, head bc6e24c9da95c40cd1653fab57a2726c878b015e. Its sole changed path is proofs/oeis-a303543.R1.H1.lean. The source Git blob is 8cc64ba264829e65469624e8b5dd7094ba849a9f, SHA-256 d7ba19286c061a51e5ef22f2a5d39023e72de7ec9dd1810bfadb2e23435dead5.

The submitted declaration has type OMA.R_oeis_a303543_R1.H1. The committed reduction defines this as
\[
 \forall n\in\mathbb N,\quad n\le300\implies
 \left(1<n\implies \exists a,b,k,m\in\mathbb N,\quad
 0<k\ \land\ 0<m\ \land\ a^2+b^2+C_k+C_m=n\right).
\]
The reduction and catalog statement blobs are 377e404bf71b6534defb898e76533f9f99d77e8c and 404f30346a3034207b9e91ee8c0615b72e4daaae. The parent reduction also requires H2, whose range is every \(n>300\).

**Source checks.** The proof has 301 ordered branches. The hypotheses at zero and one are contradictory. All 299 remaining literal tuples satisfy their precise branch equation, positivity of both Catalan indices, and even the optional orderings \(a\le b,\ k\le m\). The largest square base is 17. The index values \(1,\ldots,5\) give Catalans \(1,2,5,14,42\), checked by both the convolution recurrence and the central-binomial formula. The two private numerical lemmas use the central-binomial theorem and kernel decision. An independent enumeration of the square and Catalan sumsets covered all 299 integers. The two end certificates are \(2=0^2+0^2+1+1\) and \(300=3^2+17^2+1+1\).

**Limit on extrapolation.** The integer 562 cannot use just the five Catalan values appearing in these certificates. For each of their 15 pair sums \(s\), the recorded witness is a prime \(p\equiv3\bmod4\) dividing \(562-s\) to exactly the first power. Such a prime dividing a sum of two squares must divide both square bases, a contradiction. The full conjecture permits \(562=5^2+20^2+C_3+C_6\). More generally, distinct primes \(p_s\equiv3\bmod4\) and simultaneous congruences \(n\equiv s+p_s\bmod p_s^2\) exclude any fixed finite set of shifts on an infinite arithmetic progression. The unrestricted assertion therefore needs unbounded Catalan indices.

Run python audit_source.py /path/to/checkout at the reviewed commit. The exact source identities, witness counts and obstruction certificates are recorded in verified_source.json.

**Hosted evidence.** The controller independently reported that run 46373856024 returned an accepted verdict for this exact H1 target with axioms propext, Classical.choice and Quot.sound. The workflow archived verdict.json and pr.txt. The guard was reconstructed from the frozen checker. This reviewer assessed the committed mathematical proof and did not download that artifact or perform a separate Lean compilation. H2 and the unrestricted parent remain unresolved by PR 33.
