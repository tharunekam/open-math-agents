# One-vertex extension and independent-set deletion

For $k\ge1$, $h(k+1)-1$ equals the minimum order of a finite triangle-free $k$-chromatic graph $F$ with the following property. There is an independent set $I$ which uses **all** $k$ colours in **every** proper $k$-colouring of $F$.

For the forward direction choose an order-minimizing $(k+1)$-chromatic witness $H$ and delete a vertex $v$. Deletion lowers the chromatic number exactly once because the smaller graph cannot attain $k+1$ and adding back one vertex costs at most one colour. If some proper $k$-colouring of $F=H-v$ misses a colour on the independent set $I=N_H(v)$, assigning that colour to $v$ is a contradiction. Conversely, adjoining a vertex with precisely such an independent neighbourhood $I$ preserves triangle-freeness and requires one more colour.

The universal quantifier over colourings has a second finite test. For $k\ge2$ and a $k$-chromatic $F$, $I$ has the property if and only if for every maximal independent set $C$ of the induced graph $F-I$, the graph $F-C$ still has chromatic number $k$. Indeed, if $F-C$ can use $k-1$ colours, give $C$ the last colour, which is then missing on $I$. Conversely, if a $k$-colouring misses colour $a$ on $I$, extend its class of colour $a$ to a maximal independent set within $F-I$ and restrict the other $k-1$ colours to the complement. Enlarging $I$ to a maximal independent set of $F$ preserves the property as well.

A necessary condition therefore is that every independent $C$ disjoint from $I$ has $|C|\le |V(F)|-h(k)$. Further, $F-I$ itself requires $k$ colours for $k\ge2$: otherwise one can give the entire nonempty $I$ the last colour. Hence $k\le|I|\le |V(F)|-h(k)$. In particular, a single independent neighbourhood cannot increase the chromatic number of an order-minimizing witness when $k\ge2$.

More generally, removing a nonempty independent set $A$ from an order-minimizing $(k+1)$-chromatic $H$ leaves an induced graph of chromatic number exactly $k$. A lower value would permit a $k$-colouring of $H$ by assigning one new colour to $A$. An upper value would contradict minimal order. Taking $A$ maximum yields
$$
 h(k+1)-h(k)\ge\alpha(H)\ge\left\lceil\frac{h(k+1)}{k+1}\right\rceil .
$$
In the last inequality, some colour class of a $(k+1)$-colouring has at least the average size. In particular $h(k+1)/(k+1)\ge h(k)/k$. Also $\alpha(H)\ge k$: each vertex of the vertex-critical graph $H$ has degree at least $k$, and its neighbours are independent.

This exact criterion provides a finite search for an extension at a given order. The normalized monotonicity and lower bound on increments do not give the upper estimate required in R2.H2.
