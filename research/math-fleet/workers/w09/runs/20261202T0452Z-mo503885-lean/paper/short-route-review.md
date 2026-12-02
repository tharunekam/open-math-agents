# A direct proof of the factor-five conclusion

Use statistical distance $d$ and write $\varepsilon=d(\mu,\mu*\mu)\le1/20$. This note takes the clipping, energy and rounding arguments in Sections 1–3 of the written proof, SHA-256 7bdaa117b71aa3c630f7d7be1516d743b74a0005a1453c6f6ade56aed1498ed7. These sections work for every finite group. They construct $a=1-\beta$, a probability $\nu$, a positive measure $r$ of mass $\beta$, and a subgroup $H$ with the following estimates:
$$
 \mu=a\nu+r,\quad 0\le\beta\le3/20,\quad \gamma\ge0,\quad
 \beta+(2-3\beta)\gamma\le3\varepsilon,\quad
 \tau\le\gamma/a+\varepsilon/a^2,\quad
 d(\nu,U_H)\le4\tau/3.
$$
The final estimate follows directly before inserting the numerical upper bound $\tau\le1/8$ in the two cardinality cases of the rounding argument. The two separate error sums there are both bounded by $4F\tau/3$. The numerical bound on $\tau$ remains essential for the overlap dichotomy that constructs $H$.

For a signed measure use half its sum norm. Since $r$ and $\beta U_H$ are nonnegative and both have mass $\beta$,
$$
 d(\mu,U_H)
 \le a\,d(\nu,U_H)+\tfrac12\|r-\beta U_H\|_1
 \le a\,d(\nu,U_H)+\beta
 \le \beta+\tfrac43\gamma+\frac{4\varepsilon}{3a}.
$$
This estimate includes $\beta=0$. The clipping budget dominates $\beta+4\gamma/3$, because $2-3\beta\ge31/20>4/3$. Since $a\ge17/20$, we obtain
$$
 d(\mu,U_H)\le\left(3+\frac{80}{51}\right)\varepsilon
 =\frac{233}{51}\varepsilon\le5\varepsilon.
$$
The last inequality is strict whenever $\varepsilon>0$. No division by $\varepsilon$ occurs. Multiplication by two yields the exact registered $\ell^1$ statement.

The paper's fourth section gives the stronger factor $7/2$ by a separate local argument. The direct proof above provides a shorter route to the requested factor $5$ for formal verification. Both use the same actual subgroup and finite nonabelian convolution. This is an independent mathematical check of the direct argument; a compiler or platform verdict is a distinct item of evidence.
