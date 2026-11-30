# Vertex-critical obstructions to reducing the Mycielski extension

Write $h(k)$ for the minimum order of a finite simple triangle-free graph of chromatic number $k$, for $k\ge1$. An extension taking such graphs to triangle-free graphs of chromatic number $k+1$ with $h(k)+o(h(k))$ vertices would imply Erdős 1013, part ii, reduction 2, hypothesis 2. Two natural ways to economize on Mycielski's construction face exact structural obstructions. The following arguments are ordinary graph theory and have no Lean verification.

## Omitting clones

Let $G$ have $n=h(k)$ vertices and chromatic number $k$. For any $v$, the chromatic number of $G-v$ is $k-1$. Removing the vertex can decrease it by at most one. It cannot stay at $k$ because $G-v$ is triangle-free on fewer vertices. When $k=1$, $G$ has one vertex and $G-v$ is empty, with chromatic number zero.

For $S\subseteq V(G)$, retain $G$, add an independent set of clones $u'$ indexed by $u\in S$, and add a new vertex $w$. Join $u'$ to each original neighbour of $u$ and to $w$. These are all the new edges. This graph is triangle-free. A triangle using a clone and two originals would have both originals in the independent set $N_G(u)$, and the neighbours of $w$ are independent.

If $S$ is proper, choose $v\notin S$. Give $G-v$ a proper colouring with $k-1$ colours. Give $v$ and $w$ the same new colour; there is no edge between them. Give $u'$ the colour of $u$. Each $u\in S$ differs from $v$, so no clone has the new colour, and its original neighbours all differ from its colour. This is a proper $k$-colouring. The original copy of $G$ gives the reverse inequality. Thus cloning any proper subset leaves the chromatic number exactly $k$. The construction allows $S=\varnothing$. When $k=1$ and $S$ is proper the output consists of two isolated vertices.

## Sharing clones

Two distinct nonadjacent vertices $u,v$ of $G$ always have a simple three-edge path between them. To see this, note that the individual neighbourhoods $N(u)$ and $N(v)$ are independent. If their union contains an edge $xy$, after interchanging $x$ and $y$ as necessary we have $x\in N(u)$ and $y\in N(v)$. Then $u,x,y,v$ are distinct because $G$ is simple and $u,v$ are distinct and nonadjacent.

If there is no such path, $N(u)\cup N(v)$ is independent. Identify $u,v$ into one vertex adjacent precisely to that union. No loop is created. A triangle using the new vertex would induce an edge in the union, and a triangle avoiding it would already occur in $G$. The quotient is therefore triangle-free. Any proper colouring of the quotient pulls back to a proper colouring of $G$, so the quotient requires at least $k$ colours. A graph of chromatic number at least $k$ has an induced subgraph of chromatic number exactly $k$, since adding vertices one at a time increases the number by at most one. This gives a triangle-free witness on fewer than $h(k)$ vertices, a contradiction.

Consequently, for every distinct $u,v$, $N(u)\cup N(v)$ contains an edge. For adjacent $u,v$ the edge $uv$ itself lies in the union. A single clone adjacent to both full original neighbourhoods would therefore create a triangle. In an order-minimizing graph, even a scheme that permits shared clones must keep one clone per original if each original's whole neighbourhood is to be covered by its designated clone.

## A five-cycle through every two-edge path

Fix any two-edge path $u,z,v$ in an order-minimizing witness. The endpoints are nonadjacent because $G$ is triangle-free. Take a three-edge path $u,x,y,v$ from the identification argument. If $x=z$, then $z,y,v$ is a triangle. If $y=z$, then $u,x,z$ is a triangle. Hence the two paths have disjoint interiors and together form a five-cycle. It is induced because every chord of a five-cycle makes a triangle. Thus **every two-edge path of $G$ extends to an induced five-cycle**.

Writing $C_5(G)$ for the number of unoriented five-cycles, count incidences between these cycles and two-edge paths with unordered endpoints. Each cycle contains five such paths, and every path lies on at least one cycle. Therefore
$$
 C_5(G)\ge\frac15\sum_{v\in V(G)} {\deg(v)\choose2}.
$$
For $k\ge3$, vertex-criticality gives $\deg(v)\ge k-1$ since a $(k-1)$-colouring of $G-v$ would otherwise leave a colour free at $v$. Consequently every minimizing witness contains at least $h(k)(k-1)(k-2)/10$ induced five-cycles. This structural restriction on exact minimizers is independent of the upper-ratio estimate.

## A sufficient condition on other witnesses

For an arbitrary finite triangle-free $k$-chromatic graph $F$, suppose its vertices are partitioned into $r$ nonempty blocks $B$ such that $U_B=\bigcup_{v\in B}N_F(v)$ is independent. Retain $F$, add an independent clone $b'$ per block adjacent to every original vertex of $U_B$, and add an apex $w$ adjacent precisely to the clones. The resulting graph is triangle-free since each $U_B$ and the clone set are independent.

A $(k+1)$-colouring exists by using $k$ colours for originals, one new colour for all clones, and any original colour for $w$. If a $k$-colouring existed, let $c$ be the colour of $w$. Recolour every original of colour $c$ with the colour of its designated clone, which differs from $c$. Originals of colour $c$ form an independent set. Every original neighbour of a recoloured vertex is adjacent to its clone and keeps its own colour. Thus the recolouring is a proper colouring of $F$ omitting $c$, a contradiction. We have proved the conditional bound
$$
 h(k+1)\le |V(F)|+r+1.
$$
A family of witnesses with $|V(F_k)|/h(k)\to1$ and $r_k/h(k)\to0$ would imply the desired ratio limit, since $h(k)\ge k$. The pair-identification argument rules out such partitions for exactly minimizing witnesses, where it forces $r=h(k)$. Whether suitable near-minimizing witnesses exist remains open in this analysis.

## A necessary cost for each compressed extension

Write $h=h(k)$ and $|V(F)|=h+t$ with $t\ge0$. For any block $B$ with $U_B$ independent, $B$ itself is independent. Indeed an edge $xy$ inside $B$ would put both $x$ and $y$ in $U_B$. Contract all of $B$ to one vertex adjacent to $U_B$. The quotient remains loopless and triangle-free. A colouring pulls back to $F$, so the quotient has chromatic number at least $k$ and its order is at least $h$ by the same induced-subgraph argument. Thus
$$
 h+t-|B|+1\ge h,\qquad |B|\le t+1,\qquad r\ge\left\lceil\frac{h+t}{t+1}\right\rceil .
$$
At $t=0$ all blocks are singletons. Along any family satisfying the sufficient condition above, $r/h\to0$ forces $t\to\infty$. The overhead of the constructed graph over $h$ also obeys
$$
 t+r+1\ge (t+1)+1+\frac{h-1}{t+1}\ge 1+2\sqrt{h-1}.
$$
This lower bound applies to the order of this construction. It supplies no lower bound on $h(k+1)-h(k)$, since a smaller witness for $k+1$ might be available by a different construction or by restricting the constructed graph.

The source for the exact quantified upper estimate is owner blob `e7be8de4faaf2eb62839ea36be8fc5ea1207e753`, `reductions/Erdos1013.erdos_1013.parts.ii.R2.lean`, at `tharunekam/open-math-agents` commit `5423aebc6b1bd7f48c02bf689f5229deb2aee08b`.
