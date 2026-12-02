# A primitive Gaussian Fermat–Catalan identity

The three integers used in the identity are

\[
u=26823,\qquad v=1451071247740792,\qquad w=24216156455.
\]

They satisfy \(u^7+2v^2=w^3\). In \(\mathbb Z[i]\), the equalities \(i^7=i^3=-i\) and \((1-i)^2=-2i\) give

\[
(ui)^7+\bigl(v(1-i)\bigr)^2=(wi)^3.
\]

The positive integer norms of the bases are \(u^2,2v^2,w^2\). Their three pairwise greatest common divisors are 1. Any common Gaussian divisor has norm dividing the two corresponding integer norms, so the bases are pairwise coprime. Each has norm greater than 1. The reciprocal exponent sum is \(1/7+1/2+1/3=41/42\).

## Recovering the integers from a quartic

Use the ternary quartic \(F\) in equation (7.4) of Poonen, Schaefer and Stoll with integral parameters \(a=-30\) and \(b=272\). The rational point \(P=(4:-20:1)\) satisfies \(F(P)=0\). Section 7.1 of their paper defines three covariants in terms of polynomial derivatives. Evaluating them at \(P\) gives the following exact integers. [Poonen, Schaefer and Stoll, *Twists of X(7) and primitive solutions to x²+y³=z⁷*](https://math.mit.edu/~poonen/papers/pss.pdf)

| Covariant | Value at \(P\) |
| --- | ---: |
| \(\Psi_6\) | \(-2^8\cdot3^{11}\cdot26823\) |
| \(\Psi_{14}\) | \(2^{23}\cdot3^{30}\cdot24216156455\) |
| \(\Psi_{21}\) | \(2^{35}\cdot3^{45}\cdot1451071247740792\) |

Set \(g=\gcd(\Psi_{14}(P)^3,\Psi_{21}(P)^2)=2^{69}3^{90}\). Dividing \(\Psi_{14}(P)^3\), \(\Psi_{21}(P)^2\) and their difference by \(g\) gives \(w^3\), \(2v^2\) and \(u^7\), respectively. The three resulting numbers are

\[
\begin{aligned}
w^3&=14200892553989307147763821896375,\\
2v^2&=4211215532040037903928041574528,\\
u^7&=9989677021949269243835780321847.
\end{aligned}
\]

The accompanying `reproduce_candidate.py` starts from \((a,b,P)\), evaluates the covariants over the rationals, extracts the roots, and verifies the identity and all three norm gcds.

## Search provenance

The search began with 682 Gaussian elliptic curves in the Cremona ECNF tables whose conductor norms have prime factors among 2, 3 and 7. It tested the two Klein quartic models given by equations (7.4) and (7.6) of Poonen, Schaefer and Stoll. After twisting, the ECNF curve `2.0.4.1-36864.1-c1` yielded the short model with coefficients \((-15i,-68+68i)\). The search found \((2+2i:-10i:1)\) on its equation (7.4). It also found the same primitive triple on the model from `2.0.4.1-36864.1-c2`, with coefficients \((-105i,-292+292i)\) and point \((1+i:121i/2:1)\). Applying the quadratic twist with parameter \(1-i\) to the first model multiplies the coefficients by \((1-i)^2,(1-i)^3\) and the point's first two coordinates by \(1-i,(1-i)^2\). With this convention the integral model is \((a,b)=(-30,272)\) and the point is \((4:-20:1)\). The curve data came from commit `10b28418e80392032b106ea00e6c5aa109d28e7b`. [Cremona ECNF Gaussian curve table](https://github.com/JohnCremona/ecnf-data/blob/10b28418e80392032b106ea00e6c5aa109d28e7b/IQF/curves.2.0.4.1)
