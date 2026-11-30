# Independent review: arbitrary dyadic powers in the {3,5,7,r} family

**PASS at the stated scope.** The ordinary proof establishes, for every prime r>7, all nonnegative integers a,b,c,d,e, and every n>=2,

\[
s_{2^a3^b5^c7^d r^e}(n)\ge 29/327040>0.
\]

Here C_1=1-x, C_d=Phi_d for d>1, and s_M(n) is the coefficient of x^n in the complete sum of (C_d+C_d^{-1})/(2d) over d dividing M. This is a complete proof of this auxiliary family, conditional only on the explicitly frozen and previously reviewed parent results. It does not prove the growing canonical cutoff sign conjecture, arbitrary four-odd-prime supports, or a Lean catalogue obligation.

## Exact reviewed inputs

| File | SHA256 |
|---|---|
| FOUR_PRIME_DYADIC.md | 35b6dc5c84aedb14ecf36b9224062c6bd12b302a2e899bc986d85b59cf8bc8ac |
| four_prime_dyadic.py | 02d2d814319620a9f8532af3887d27fdb65eab458c7bd0a90a5b73a30a543890 |
| FOUR_PRIME_DYADIC_CERTIFICATE.json | a95ede2bedcbc29657c9a16243d457f27cf377f01a49ba31127bfa8b1e23e364 |
| AUTHOR_MANIFEST.json | 0ddbfe69930940f61adcbabfaa4a3478fa744214367de2a6774d1db4e5ca9a59 |

The reviewer is the root agent, separately from the Green author agent. The ten parent dependencies were checked against their frozen hashes. Their earlier universal theorems and independent reviews are reused; this review does not count their historical computations as new work.

## Universal mathematical argument

The normalization is consistent at divisor 1 and coefficient degree 1. Every h_d(1) vanishes, while the d=1 contribution to the dyadic kernel at odd m=1 exceeds its envelope constant by 2^(-t-2). The lower envelope therefore remains valid at this exceptional degree.

Sorting every divisor by its power of 2 gives the displayed dyadic identity exactly. The cases a=0, a<=v_2(n), and odd n cover all noncritical situations, including zero odd-prime exponents. In the critical case the positive weights sum to 2-2^(-t), the negative weight is -2^(-t-1), and the total absolute weight is 2-2^(-t-1). The inherited odd lower bound L=29/163520 and upper bound U=731/480 give the increasing tail bound. At t=12 it is 84769/502333440, greater than L/2.

For t=1 through11, the extra-prime contribution is bounded in absolute value by 131 times the kernel's absolute weight divided by 48(r-1). All11 exact prime thresholds and all37 remaining prime/valuation pairs were independently checked. The bound is monotone for larger r, so the finite list exhausts the unbounded fourth prime.

For each nonempty odd support D, the finite polynomial has degree less than D and the reciprocal is periodic with period D. The odd argument window1..3D therefore covers the full prefix and every permitted residue in the tail, including each divisibility class. Prime-power substitution commutes with the dyadic kernel because its scale is odd. The exact interior and boundary masses lie on the stated two segments, and separate affinity proves that the product vertices bound all finite exponent choices and their limiting endpoints.

The valuation-one repair also exhausts its domain. An absent boundary among3,5,7 excludes the entire bad BBB line. A positive valuation in one of these primes restricts its interpolation parameter to at most1/p; all63 newly relevant endpoints are positive. In the remaining case the three valuations vanish and the boundaries are present, so all higher3/5/7 powers contribute zero. The identity retaining the full105 block and the complete J_r block follows by sorting the r-power divisors. It retains the same argument within each block. Its two r-divisibility classes and three mass endpoints are valid for arbitrary r exponent, including exponent zero. This avoids the independently unattainable minima that caused the raw envelope failure.

Together these cases prove the exact uniform bound. The restricted finite calculation is a certificate for periodic cases, not a cutoff on the theorem's n.

## Independent computation

The reviewer script imports none of the author's Python modules. It constructs all63 cyclotomic polynomials by the Newton recurrence from Ramanujan sums, computes the inverse coefficients by separate formal-series division, and verifies the finite identity C_D times its inverse period equals1-x^D. All63 resulting array hashes match the frozen core data.

It then evaluates each dyadic kernel by a direct weighted sum, independently reproducing all3246 class minima together with their witness and class count, all3294 product vertices, all63 restricted endpoints, and all14 correlated J classes over10296 odd arguments. The separate105 block checks all72 admissible degrees, including degree1. The minima are113/76440 for the repaired t=1 finite cases and1/20 for the other finite cases. Both exceed29/327040.

The adjacent machine receipt records these checks and binds the exact certificate and reviewer script hashes. No floating-point estimates, random samples, Lean compilation, or official catalogue acceptance were used or claimed.

## Reproduction

Run the independent verifier with this packet and the mathematical root from the earlier304-file packet:

```sh
python independent_four_prime_dyadic_review.py --packet /path/to/new-packet/four-prime-dyadic --frozen-root /path/to/prior-packet/math/a086811-three-prime
```

An optional --receipt path writes a new arithmetic receipt. The default command is read-only. The parent-relative paths in the author's note refer to that frozen mathematical root. The author proof, certificate, and parent files were not changed during independent review.
