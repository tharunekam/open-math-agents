# A fixed factor obstruction for bounded deletion colors

## Exact finite statement

For an integer t at least two, let h_t be the minimum order of a finite
triangle-free graph of chromatic number exactly t. The accepted finite
cover theory supplies both a witness and attainment for each such minimum.

Let p and k be positive integers, put q=p+k, and let b be a nonnegative
integer. Suppose the following finite data are given:

- A triangle-free graph F with N vertices.
- An actual independent color-cover family on F at palette q, with r
  members. Thus every proper q-coloring and every apex color have a family
  member containing every other color.
- A vertex set S for which the induced graph F[S] is p-colorable.
- An explicit triangle-free graph H of chromatic number q and order n.
- The exact count identities N=n+b and n=|S|+r.

Let M=N+r+1 be the order of the actual independent-clone-and-apex extension.
Then

\[
  (2^p+1)h_q+2^{p-1}(b+1)+1\;\le\;2^p M.
\]

No exact chromatic-number assumption on F is needed: the actual cover is
the premise forcing non-q-colorability of its extension. The explicit
graph H supplies the comparison with the input minimum. H need not be
identified with an induced subgraph of F for this inequality.

## The graph-level deletion bound

Delete the original vertices S and the apex from the extension. The removed
set is p-colorable: use the supplied coloring of F[S] and any one of its p
palette colors for the apex, which has no original neighbors. Positivity
of p is what allows this color for the apex.

The remaining graph has

\[
  N-|S|+r=2r+b
\]

vertices. It is triangle-free and is not k-colorable. Otherwise a coloring
of the remaining graph with k colors and the coloring of the removed set
with a disjoint p-color palette would give a q-coloring of the complete
extension, contradicting the actual cover property.

The accepted exact-successor extraction theorem therefore gives a finite
triangle-free graph of chromatic number exactly k+1 on the same residual
vertex set. Consequently

\[
  h_{k+1}\le 2r+b.
\]

The explicit input H also gives h_q<=n. Add twice this inequality to the
residual inequality, then add b+2. This proves

\[
  2h_q+h_{k+1}+b+2\le2(n+b+r+1)=2M.\tag{1}
\]

This is the genuine graph-level multiclass bound reviewed in
`MulticlassDeletionAppend.lean`. It does not follow merely from a numerical
growth envelope: its residual witness uses the actual cover, its actual
extension, and the supplied coloring of the deleted set.

## The finite comparison between the two minima

For every t at least two, start with a minimum graph of order h_t. Its full
neighborhood family has h_t independent members and is an actual cover at
palette t. The accepted extension theorem constructs a triangle-free graph
of chromatic number t+1 and order 2h_t+1. Thus

\[
  h_{t+1}+1\le2(h_t+1).
\]

Iterate this inequality p-1 times, starting at t=k+1. Every intermediate
palette is at least two, and the final palette is k+1+(p-1)=q. If
A=2^(p-1), the result is

\[
  h_q+1\le A(h_{k+1}+1).\tag{2}
\]

This is a finite upper-construction comparison. It neither assumes nor
proves convergence of consecutive minimum-order ratios.

## Combining the bounds without subtraction or division

Use (2) in the following additive calculation and then apply (1):

\[
\begin{aligned}
  (2A+1)h_q+A(b+1)+1
    &=2A h_q+(h_q+1)+Ab+A\\
    &\le2A h_q+(A h_{k+1}+A)+Ab+A\\
    &=A(2h_q+h_{k+1}+b+2)\\
    &\le2AM.
\end{aligned}
\]

Since p is positive, 2A=2^p. This proves the stated integral inequality.
All constants remain meaningful when b=0 and when p=1.

| Deleted palette size | Resulting exact integral bound |
|---|---|
| p=1 | 3h_q+b+2 <= 2M |
| p=2 | 5h_q+2b+3 <= 4M |
| p=3 | 9h_q+4b+5 <= 8M |

## Consequence and scope

Since q is at least two, h_q is positive. The integral bound gives

\[
  \frac{M}{h_q}\ge
  1+2^{-p}+\frac{2^{p-1}(b+1)+1}{2^p h_q}.
\]

In particular, under the stated complementary-count shape, a bounded
number of colors for the deleted set leaves a fixed factor gap above the
input minimum. If all such constructions use p<=P, their output/input-
minimum ratio is at least 1+2^(-P). Allowing more added originals b cannot
remove this obstruction.

There is also an exact necessary condition for a proposed integer-weight
budget. If w is a positive integer and w*M<=(w+1)*h_q, then necessarily
w<2^p. Indeed, multiplying the integral bound by w and using the proposed
budget gives

\[
  w h_q+w\bigl(2^{p-1}(b+1)+1\bigr)\le2^p h_q.
\]

The second term is positive, so w>=2^p is impossible.

This excludes only constructions satisfying the precise graph and count
premises above. It does not bound the true consecutive-minimum ratio from
below, exclude constructions with a growing deleted palette, or exclude
different relations between the retained family and the deleted original
vertices. It does not settle R2.H2. This document is an ordinary proof;
the combined integral theorem is not claimed kernel-accepted here.
