# The squarefree conditional average is negative even after averaging over 2

Take independent prime inclusions with probabilities \(1/(p+1)\) for \(p\le k\), let \(D\) be their squarefree product, and put \(F_D=\prod_{j\mid D}(1-x^j)^{-\mu(j)}\). The symmetric orientation average is \([x^k](F_D+F_D^{-1})/2\). Condition on the prime choices at most \(\sqrt k\), and average over all larger primes. These computations concern this squarefree layer.

For an odd squarefree \(d\),
\[
F_{2d}(x)=F_d(x)/F_d(x^2)=1/F_d(-x).
\]
The last identity follows from \((1-x^j)(1+x^j)=1-x^{2j}\) for odd \(j\mid d\). Thus toggling 2 multiplies the symmetric degree-\(k\) coefficient by \((-1)^k\). If prime 2 remains unconditioned, its independent average multiplies the odd-only answer by \(1\) at even degree and \(1/3\) at odd degree.

## A two-tail obstruction

Set \(k=10\). Among the odd primes below the cutoff, condition on including 3. The only larger primes are 5 and 7. Let \(P=1+x+x^2=F_3\), \(R=1/P=(1-x)/(1-x^3)\). Since \(5\cdot7>10\), the conditional expectations through degree ten for the two orientations are precisely
\[
P(x)\left(1+\frac{R(x^5)-1}{6}\right)
    \left(1+\frac{R(x^7)-1}{8}\right),\qquad
R(x)\left(1+\frac{P(x^5)-1}{6}\right)
    \left(1+\frac{P(x^7)-1}{8}\right).
\]
In the first expression \(R(x^5)=1-x^5+0x^{10}+O(x^{15})\) and \(R(x^7)=1-x^7+O(x^{14})\), giving degree-ten coefficient zero. In the second the coefficient is
\[
[x^{10}]R+\tfrac16([x^5]R+[x^0]R)+\tfrac18[x^3]R
=-1+\tfrac16+\tfrac18=-\tfrac{17}{24}.
\]
The full symmetric conditional answer is therefore **\(-17/48\)**. It is unchanged if prime 2 is fixed present, fixed absent, or averaged. The other odd core at degree ten, omitting 3, gives \(7/16\). With the actual inclusion probability for 3, the squarefree layer has positive total \( (3/4)(7/16)+(1/4)(-17/48)=23/96\). This example requires cancellation between distinct odd cores for a proof based on complete conditional pairs.

For comparison, conditioning on the 2-choice alone first permits a negative pair at \(k=5\). With 2 absent, the larger primes are 3 and 5. In the positive orientation multiplication gives \((1-x)^{-1}(1-x^3/4)(1-x^5/6)\) through degree five, with coefficient \(7/12\). The negative orientation gives degree-five coefficient \(1/6\). The symmetric answer is \(3/8\), so conditioning instead on 2 being present gives \(-3/8\). At \(k=2,3\) the cutoff contains no primes and the results are \(1/2,1/6\); at \(k=4\) both 2-choices give \(1/4\).

With 2 always averaged, the exact conditional values for degrees 2 through 10 are as follows. A dash means 3 is above the cutoff and is already averaged.

| \(k\) | No selected odd prime in the core | Core contains 3 |
|---:|---:|---:|
| 2 | \(1/2\) | — |
| 3 | \(1/6\) | — |
| 4 | \(1/4\) | — |
| 5 | \(1/8\) | — |
| 6 | \(1/3\) | — |
| 7 | \(1/18\) | — |
| 8 | \(5/24\) | — |
| 9 | \(17/144\) | \(17/144\) |
| 10 | \(7/16\) | \(-17/48\) |

The included exact check enumerates every permitted prime subset and multiplies the defining formal series directly. It also independently checks the degree-34 core \(\{3\}\), with orientation coefficients \(179/2520\) and \(-584/945\), giving mean \(-827/3024\). No signs of the full prescribed-modulus target follow from these conditional values.
