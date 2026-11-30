# Fixed-modulus localization through degree 2048

## Result

For the single modulus

$$
M=100280245065=3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31,
$$

the exact bounded computation found **no negative coefficient** of

$$
S_M(x)=\sum_{d\mid M}\frac{C_d(x)+C_d(x)^{-1}}{2d},
\qquad
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},
$$

in degrees $2\le n\le2048$. Every coefficient in this finite interval is
strictly positive. The minimum occurs at degree $211$:

$$
T_{211}=38255333417,
\qquad
[x^{211}]S_M(x)=\frac{T_{211}}{2M}
              =\frac{5465047631}{28651498590}>0.
$$

Here $T_n=2M[x^n]S_M(x)$ is the exact integer accumulator.

This is only a finite bounded result. It neither proves positivity beyond
degree 2048 nor identifies a concrete negative coefficient. The existing
independently reviewed existential counterexample at the same modulus is
unchanged. No other modulus was tested, and the degree bound was not raised.

## Exact method

The program streams all 1,024 divisors of the squarefree modulus, retaining
two truncated integer series and one integer accumulator. For each divisor
$d$, it constructs $C_d$ and its formal reciprocal modulo $x^{2049}$ from
their defining Möbius products. A factor with index $j>2048$ is congruent
to $1$ modulo $x^{2049}$ and therefore cannot affect the reported result.

For the remaining factors, multiplication by $1-x^j$ uses the descending
integer update $a_n\leftarrow a_n-a_{n-j}$. Division by $1-x^j$ uses the
ascending update $a_n\leftarrow a_n+a_{n-j}$. These are exact truncated
polynomial multiplication and formal-series division respectively. The
reciprocal product reverses every Möbius exponent.

Since $M$ is squarefree and $j\mid d$, the exponent satisfies
$\mu(d/j)=\mu(d)\mu(j)$. Divisor bit masks test the condition $j\mid d$.
After constructing the two series for $d$, the program adds

$$
\frac Md\bigl([x^n]C_d+[x^n]C_d^{-1}\bigr)
$$

to $T_n$ for each retained degree. It processes 25,600 Euler factors in
total. All arithmetic uses Python integers; rational reduction of the
minimum uses the standard-library `Fraction` type. No floating-point
operation contributes to the computation.

The constant and linear coefficients are checked during accumulation:
each direct series has constant term 1 and linear coefficient $-\mu(d)$,
and its reciprocal has constant term 1 and linear coefficient $\mu(d)$.
Consequently the final accumulator satisfies
$T_0=2\sum_{d\mid M}M/d$ and $T_1=0$.

## Reproduction and artifacts

Run `PYTHONDONTWRITEBYTECODE=1 python compute_fixed_modulus.py` from this
packet directory. The program has the modulus and degree bound fixed in
its source. It writes `BOUNDED_RESULT.json`, containing all 2,049 scaled
integer coefficients from degree 0 through degree 2048, the minimum,
and the empty list of negative degrees in the tested interval.

`ARTIFACTS.json` binds the exact source, full result, and this report by
SHA-256. This computation has not been independently recomputed or
formalized in Lean; no kernel-verification claim is made.

## Lineage and scope

This is isolated follow-through for `tharunekam/open-math-agents` at the
single modulus already used in the finite-modulus Fourier obstruction.
That earlier proof is bound by SHA-256
`823dab4f2e44722781ef8f848c9752dd032f226dac8da67149548214edb30521`;
its exact certificate is bound by SHA-256
`cdc5c5158d3dd4b373858c477e44e1efc28853ad6b7899a30ae0fb1835c6ce29`.
Those frozen files were not modified. The present finite result also makes
no claim about the catalogue's degree-dependent modulus or its full
nonnegativity question. No GitHub, fleet-control, or owner-source mutation
was performed.
