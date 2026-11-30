# What the accepted Erdős 827 leaves imply at the remaining core

**The remaining step is the geometric existence of a rainbow five-set.** For brevity let \(P\) denote reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1. Its final theorem takes all three children \(P.H1,P.H2,P.H3\) as premises. The proofs checked for PRs 20 and 22 supply its first two children. The third has separate content, even after imposing the independently reviewed \(K\ge58\) bound. The integer assignment below shows this limit concretely for the available aggregate inequalities. A separate geometric test, proved in SATURATED_CHORDS.md, couples the nearly saturated chords through the actual complex coordinates.

## Exact implication

The literal \(P.H3\) starts with a 37-point Euclidean set \(X\) with no three collinear and no four concyclic. Its other premises are

\[
\begin{split}
23310+21\delta&\le EX,\\
38h&\le222+\delta,\\
778554&\le46d+N,\\
N+18\delta&\le803862,
\end{split}
\]

and the existence of a vertex with two **distinct** radii whose fans each contain at least 13 triangles. Here \(h\) is the number of convex hull vertices, \(d\) counts bad four-sets, \(N=E_1\) is the ordered fan energy, and \(\delta\) is the doubled pair deficit. The conclusion is a five-point subset whose ten triangles have pairwise distinct circumradii. Assuming that conclusion fails, the weighted leaf supplies the third inequality by disjunction elimination and the fan leaf supplies the fourth. The reviewed shadow argument then gives at least 58 dense vertex–radius pairs. Because a vertex can support several such pairs, this is compatible with the final density premise of \(P.H3\).

The direct reduction has Git blob 1248d1e17e49d400e3e317b370a8e9fcf9a16a66. The recorded ordinary argument has blob 3f63748a71c07065b1a6f0e73883651d226dd7f6 and its independent review has blob 37d57c9c82f3913f9f8cc368d3c7fdea6cb20b39. At reviewed main 5f6ad4f06bff89441b747a758069a716ffaac40e, the complete registered reductions tree matched the checkpoint's tree 19b8f7e97ff198a9a3fb3da57e0e41aa74047885. The accepted siblings make no further child of this tree a formal consequence by direct reduction composition. The older one-dense-radius-per-vertex branch, which would force \(K\le37\), already has its own composition. The alternative remaining reductions require geometric conclusions from marked blocks, rich radii or matchings; none has \(K\ge58\) as its registered conclusion. No inference about the published theorem's falsity follows from this analysis. [Exact three-child reduction](https://github.com/tharunekam/open-math-agents/blob/5f6ad4f06bff89441b747a758069a716ffaac40e/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean) · [Reviewed mathematical checkpoint](https://github.com/tharunekam/open-math-agents/tree/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3)

## Integer model of the endpoint inequalities

Set \(K=58\), \(\delta=x=y=F=B=U=0\), \(H=1520\), \(\Phi=21978\), \(g=1332\), and \(h=3\). Here \(x,y\) count two-pair and monochromatic four-sets, \(F\) is packing slack, \(B\) is the four-cycle correction, \(U,H\) are the shadow quantities, and \(\Phi\) is the degree-two graph slack. The following histograms satisfy the retained counts.

| Quantity | Specification |
|---|---|
| Radius fibers through each of 16 apices | One of size 36, 49 of size 12, one of size 6 |
| Radius fibers through each of the other 21 apices | Two of size 36, 46 of size 12, one of size 6 |
| Triple extension degrees | 1,332 triples of degree 5 and 6,438 of degree 6 |
| Five-sets with \(0,1,2,3,4,5\) bad faces | \(107747,315981,0,1000,1200,9969\) |
| Other counts | \(d=11322,\ N=305190,\ EX=50112,\ E=107747,\ V=7600,\ S=6118,\ T=13200\) |

Every apex carries 630 triangles. Thus the partitions have exactly 58 dense fibers and give \(N=255078+864K\), with 21 apices meeting the two-radii condition at the level of the partitions. For the shadow counts, the 7,770 triples have degree sum \(4d\). The 435,897 five-sets have bad-face sum \(33d\). Their second binomial moment is 109890 on each side of the triple/five-set shadow identity. In particular \(5H=2U+V\) exactly. For the retained disjoint-block estimate, \(S\) denotes total orders of the removed blocks and \(T\) the induced three-vertex path count. The two separate scalar upper bounds on \(S\) both hold, as does the lower covering bound. For the local degree-two component counts, 18 of the size-12 fans at each apex may individually be paths, and all its other fans individually cycles of length at least six. This produces exactly 1,332 degree-one line-graph vertices and the specified \(\Phi\).

The four scalar premises of \(P.H3\) have respective slacks 26,802, 108, 47,448 and 498,672. The retained inequality \(2E+4A+\Phi\le N+23310+12y\) has slack 452, where \(A=22644-\delta\). The companion checker verifies these integer identities, the two original accepted bounds and the displayed endpoint bounds directly.

This assignment describes independent counts. It asserts no common triangle coloring, collection of simultaneously realized links, family of four-sets, or planar configuration. Its purpose is to exclude a proof by rearranging the checked scalar relations alone. A proof at the first endpoint needs additional structure that these variables lose. The rectangular-hyperbola and packing argument supplies strong control precisely there, where \(\delta\le46\). The companion complex-coordinate lemma turns that condition into a requirement that at least 643 of the 666 chords appear exactly once among certain explicit equal-direction pairs. Proving that condition incompatible with the remaining geometry would eliminate \(K=58\). A complete proof must also treat \(K>58\).

## Reproduction

Run the following command in this directory to reproduce the integer calculations.

~~~sh
python3 -I check_endpoint.py
~~~

The scalar endpoint and the common-coordinate lemma are ordinary research. Neither has been checked in Lean, and no exact catalog proof or repository change is claimed here.
