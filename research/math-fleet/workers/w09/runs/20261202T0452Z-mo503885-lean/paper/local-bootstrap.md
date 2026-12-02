# A local stability estimate with explicit rational constants

Let $G$ be a finite group, $H\le G$, and $u$ the uniform probability on $H$. Write $\varepsilon=\operatorname{TV}(\mu,\mu^2)\le1/20$, $\rho=\operatorname{TV}(\mu,u)\le2/5$, and use convolution for multiplication of measures. Then $\rho\le(7/2)\varepsilon$. This is a direct version of the local argument in Ben-Or–Coppersmith–Luby–Rubinfeld, Theorem 6.

Set $a=\mu(G\setminus H)\le\rho$, and split $\mu=b+c$ into its restrictions to $H$ and its complement. A product of exactly one element of $H$ is outside $H$, so $\mu^2(G\setminus H)\ge 2a(1-a)$. Testing the event $G\setminus H$ in TV yields $\varepsilon\ge a(1-2a)$. On $1/10\le a\le2/5$, the minimum of the concave quadratic is $2/25>1/20$. Hence $a<1/10$ and $a\le(5/4)\varepsilon$.

Define the signed mass $v=b-(1-a)u$ and its sum norm $z=\|v\|_1$. Since $v$ is supported in $H$ and has zero mass, $uv=vu=0$. Moreover
$$
2\rho\le2a+z,\qquad z\le2\rho\le4/5
$$
by two applications of the triangle inequality to $b-u$ and $v$. On $H$, one has $\mu^2=b^2+(c^2)|_H=(1-a)^2u+v^2+(c^2)|_H$. Thus
$$
\|(\mu^2)|_H-(1-a)u\|_1
 \le (a-a^2)+z^2+\|c^2\|_1=a+z^2.
$$
The sum norm of the defect on $H$ is therefore at least $z-a-z^2$. The sum norm of the defect on the complement is at least its mass there, which is at least $a-2a^2$. Adding gives $z(1-z)\le2\varepsilon+2a^2\le3/25$. On $1/2\le z\le4/5$, the concave quadratic has minimum $4/25>3/25$. Hence $z<1/2$ and $z\le4\varepsilon+4a^2\le4\varepsilon+(2/5)a\le(9/2)\varepsilon$.

Finally $\rho\le a+z/2\le(7/2)\varepsilon$. Multiplying both statistical distances by two gives the same ratio in the sum norm. The proof includes defect zero and both endpoints in the hypotheses. [Original local argument](https://dominoweb.draco.res.ibm.com/reports/rc23465.pdf#page=13)
