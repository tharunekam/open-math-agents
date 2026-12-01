# A373611.R1.H3: reflection and stretched-exponential exception bound

Repository: tharunekam/open-math-agents only. Complementary research under a worker-only lease, not exact-target admission. Original statement credit @niclorusso; reduction credit @julianibarz; the original question is Somu and Tran (2024), Conjecture 13. Prior density-one and square-discriminant notes remain separate. This is an ordinary argument, self-reviewed only; no claim of literature novelty or registered closure.

Write P(k)=k(7k-5)/2 for k>=0, sigma for the positive-divisor sum, and C(n) for the literal pointwise H3 property: n=P(k)+prod(fs) with k>=0, positive list entries, each at most sigma(product of preceding entries)+1. H3 demands C(n) for every n>325808.

## Theorem

For every 0<theta<(7/121)^2 there exist constants A_theta,b_theta>0 such that, for sufficiently large X,

  #{1<=n<=X : not C(n)} <= A_theta X exp(-b_theta (log X)^theta).

Also, for every fixed positive squarefree d, only finitely many n with 56n+25=d x^2 (x a positive integer) can fail C(n). Neither conclusion establishes H3 at the exact threshold. Any unbounded sequence of failures must have squarefree discriminant kernels tending to infinity.

## 1. New reflection bound

Suppose m>=1 is a nonzero square modulo 7, and P(k)=n modulo m has a root 0<=k<2m. Pick j in {1,2,4} with mj=1 modulo 7, and put s=(5+2mj)/7. This is integral and 0<=s<2m because 5+8m<14m. Let l be the representative of s-k modulo 2m in [0,2m). Then k+l=s or s+2m. The identity

  2(P(k)-P(l))=(k-l)(7(k+l)-5)

shows m divides P(k)-P(l), since 7(k+l)-5 is 2m times j or j+7. Both k and l are valid roots. For z=min(k,l), 14z<=7(k+l)<=22m+5, so P(z)<=7z^2/2 <= (121/14+o(1))m^2 as m grows. The o(1) is uniform in the root. This is new compared with the earlier [0,2m) bound, which gave 14m^2.

## 2. Improved deterministic chain criterion

Fix constants R>121/7 and 121/14<A<R/2. For all sufficiently large N, suppose N<=n<2N, c is odd and a nonzero square modulo 7, c<=N^(1/16), sigma(c)/c>=R, and P has a root modulo c. Then C(n).

For each a>=0, P hits every residue modulo 2^a with an index in [0,2^(a+1)). For a=0 use 0. If T=2^(a+1), then P(k+T)-P(k)=2^a(14k+7T-5), an odd multiple of 2^a, so one of k,k+T lifts a given root to modulus 2^(a+1). The same identity shows input congruence modulo 2^(a+1) preserves P modulo 2^a. For odd c, input congruence modulo c preserves P modulo c because 2 is invertible.

Choose the largest a>=0 with A(2^a c)^2<=n; it exists for large N as c<=N^(1/16). Put m=2^a c. Then A m^2<=n<4A m^2 and 2^a=m/c>N^(7/16)/sqrt(4A). CRT gives a root k in [0,2m). Since 2 is a square modulo 7, m is a nonzero square there. Step 1 gives z with P(z)<A m^2<=n for all large N. Thus q=(n-P(z))/m is a positive integer and q<4A m. By multiplicativity, sigma(m)/m=(2-2^(-a))sigma(c)/c>= (2-2^(-a))R>4A for large N. Also c<=2^(a+1). The list of a copies of 2, then c, then q has the required product. Each 2 is paid by the preceding power of 2; c is at most sigma(2^a)+1=2^(a+1); q is less than sigma(m), hence payable. All inequalities are uniform for the given R,A, and no practicality predicate is assumed.

## 3. A quantitative CRT argument

Fix theta as in the theorem. Choose R1>R>121/7 and delta with theta<delta<R1^(-2). Choose A as above. For large N put y=floor(log N/(16 log log N)), T=y^delta, S={primes p:T<p<=y}, and Q=product_{p in S} p. Then T>7, Q<=y^y<=N^(1/16), and T>=(log N)^theta eventually.

On uniform residues n modulo Q, let I_p be 1 if P(k)=n modulo p is solvable and 0 otherwise. Since 56P(k)+25=(14k-5)^2 and 14,56 are units modulo p, exactly (p+1)/2 residues are attained. The I_p are independent by CRT, with pi_p=E I_p=(p+1)/(2p)>=1/2. Set w_p=log(1+1/p) and L=sum I_p w_p. By Mertens' reciprocal-prime theorem, sum_{T<p<=y} 1/p=-log delta+o(1). The difference between this sum and sum w_p is bounded by sum_{j>T}1/(2j^2)=o(1), so liminf E L>=b=-log(delta)/2>log R1.

Choose epsilon in (0,1) and eta>0 so that (1-epsilon/2)b>log R1+2eta. Let t=epsilon T. For p in S, 0<t w_p<=epsilon and 1-exp(-t w_p)>=(1-epsilon/2)t w_p. Independence and 1-u<=exp(-u) give

  E exp(-tL)=product_p (1-pi_p(1-exp(-t w_p)))
    <=exp(-(1-epsilon/2)t sum_p pi_p w_p).

Markov's inequality therefore gives Pr(L<log R1)<=exp(-eta t) for all large N. If L>=log R1, form c as the product of the selected primes (I_p=1). If c is a nonsquare modulo 7, remove one selected prime that is a nonsquare modulo 7. Such a prime exists by multiplicativity of the quadratic character. The new c is a nonzero square modulo 7, c divides Q, and the loss in log(sigma(c)/c)=sum_{p|c} w_p is at most 1/T. For large N, log R1-1/T>=log R. CRT gives a root modulo c, so Step 2 proves C(n). The number of failures in [N,2N) is at most (N+Q)exp(-eta epsilon T)<=2N exp(-eta epsilon (log N)^theta), because each exceptional residue occurs at most N/Q+1 times. Splitting [1,X] into dyadic blocks with N>=sqrt(X)/2 plus a discarded initial segment of size O(sqrt(X)) proves the theorem, after weakening the positive constant in the exponential. This does not estimate the last exception; the constants and onset can be enormous.

## 4. Fixed squarefree kernels

For fixed positive squarefree d, use primes p=1 modulo 28d. By quadratic reciprocity (and the supplementary law for 2), d is a square modulo every such prime: p=1 modulo 4, p=1 modulo each odd prime dividing d, and p=1 modulo 8 if 2 divides d. They are also squares modulo 7. The reciprocal sum of primes in this reduced arithmetic progression diverges by the analytic form of Dirichlet's theorem. Hence a finite product c of distinct such primes can be chosen with sigma(c)/c=product(1+1/p)>=R. For every n with 56n+25=d x^2, the discriminant is square modulo each selected prime and therefore P(k)=n is solvable modulo c. For all sufficiently large n this fixed c satisfies Step 2, proving the stated finiteness. Taking finitely many d at a time gives the assertion about unbounded failure sequences. This is not uniform over d.

## Sources and validation boundary

Mertens (1874), Ein Beitrag zur analytischen Zahlentheorie, J. reine angew. Math. 78, 46-62, DOI 10.1515/crll.1874.78.46; M. B. Villarino, Mertens' Proof of Mertens' Theorem, arXiv:math/0504289, for explicit historical proof. Dirichlet (1837), There are infinitely many prime numbers in all arithmetic progressions with first term and difference coprime, R. Stephan translation arXiv:0808.1408; use reciprocal-prime divergence, not merely infinitude. Somu and Tran, On Sums of Practical Numbers and Polygonal Numbers, JIS 27 (2024), Article 24.5.1, Conjecture 13. Original repository source pin 972e6293d9f0bbfcbc8930a91220e0a2021f8958. Reduction Git blob 0a78abe4e2fe1f690de70e94a48d0b59e1f23ea6, statement blob 053ecc43fae339b261d08774d37d257b8dcf5a17.

The Lean file ReflectiveRoot.lean formalizes only the reflection arithmetic and smaller representative claim; it is an uncompiled candidate, not an official H3 proof. The finite reflection diagnostic is independent of the earlier accepted table and is not a proof. Mertens, CRT probability, divisor-sum and list-growth bridges are not formalized here. No exact target lease, checker, kernel, independent review, PR, or new catalog acceptance is claimed. The remaining all-input route would need deterministic coverage of every exceptional residue (or a genuinely new construction) and the exact threshold 325808. Do not promote the asymptotic bound to a finite-exception theorem.
