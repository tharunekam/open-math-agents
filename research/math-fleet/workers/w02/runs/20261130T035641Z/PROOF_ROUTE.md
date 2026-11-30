# Erdős 1013, part ii, reduction 2, hypothesis 1

Write $h(k)=h_3(k)$ for the smallest order of a triangle-free graph of chromatic number $k$. The exact leaf assumes that for every positive integer $m$, eventually
$m h(k+1)\le(m+1)h(k)$. It asks for the limit $h(k+1)/h(k)\to1$.

For $k\ge1$, such a graph exists. The one-vertex edgeless graph handles $k=1$, and the Mycielski theorem supplies the remaining witnesses. The minimum is therefore attained, and $k\le h(k)$ since a graph on $h(k)$ vertices needs at most that many colours.

Use a minimizing witness for $k+1$ on $n=h(k+1)$ vertices. The largest chromatic number of a triangle-free graph on $n$ vertices is at least $k+1$. The truncation lemma from the sibling upper-bound proof gives $h(k)\le n$. Its construction exposes vertices one at a time while keeping all $n$ vertices in the ambient graph. The chromatic number starts at most one, increases by at most one per step, and eventually reaches at least $k$. A truncation of chromatic number exactly $k$ is therefore available. Thus $h(k)>0$ and $h(k)\le h(k+1)$ for $k\ge1$.

Fix $\varepsilon>0$ and choose a natural $m>1/\varepsilon$. For all $k$ past both $1$ and the threshold for $m$, put $r=h(k+1)/h(k)$. Positivity and monotonicity give $r\ge1$. Dividing the given inequality by $h(k)$ gives $mr\le m+1$, so $m(r-1)\le1<m\varepsilon$. As $m>0$, this gives $|r-1|<\varepsilon$.

The three graph proofs are reused from the owner repository. The declarations identifying positivity and weak monotonicity together, and applying them to the exact ratio limit, are new in this candidate. The companion dependency manifest records the source, Git blob, SHA-256, and byte-for-byte copied proof regions. The universal upper-ratio estimate is hypothesis 2 and remains an obligation for the parent result.
