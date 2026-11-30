# Exact classification of the partial-clone construction on odd cycles

## The theorem

Let n be odd and at least five. Let G=C_n, and let S={s,t} be an
independent pair of cycle vertices. The two s–t arcs have lengths p,q
with p,q at least two and p+q=n. Exactly one of p,q is odd.

Form P(C_n,S) by the following rule:

1. Keep the cycle and add an original z adjacent exactly to s and t.
2. For every cycle vertex v outside S, add a clone v* adjacent to the
   two cycle neighbors of v. Also join v* to z exactly when v has no
   neighbor in S.
3. Add an apex adjacent exactly to the clones.

Then P(C_n,S) is triangle-free, has order 2n, and its chromatic number is

| Odd arc length | Chromatic number of P(C_n,S) |
|---|---:|
| 3 | 3 |
| At least 5 | 4 |

Equivalently, the transformation fails to raise chromatic number
exactly when one of the two cycle arcs between s and t has three edges.
This is a theorem for every odd n, not a statement inferred only from
the finite computations below.

## Common preliminary facts

Write

    T = V(C_n) minus (S union N_{C_n}(S)).

Every clone neighborhood is independent. The two cycle neighbors of a
vertex are nonadjacent because n is at least five. A clone additionally
receives z only when neither of its cycle neighbors is in S, so z has
no edge to that clone's other neighbors. The new original z has the
independent neighborhood S. An apex-containing triangle would need an
edge between two clones, and no such edge exists. These observations
prove triangle-freeness.

There are n+1 originals, n−2 clones, and one apex, giving 2n vertices.
The retained odd cycle forces chromatic number at least three. A proper
three-coloring of the cycle uses at most two colors on S, so z can take
a third color missing on S. Color all clones by a fourth color and the
apex by any one of the first three colors. This proves the uniform
upper bound of four.

We will also need the following fact about any hypothetical proper
three-coloring of P(C_n,S): the apex and z have different colors.
If they had the same color a, no member of S would have color a.
Recolor each original a-colored cycle vertex by the color of its clone.
All these clones exist, and their colors avoid a. The recoloring is
proper because the original a-color class is independent and the clone
of any recolored endpoint is adjacent to the unchanged other endpoint
of each incident cycle edge. This would two-color the odd cycle,
which is impossible.

Thus we may denote the apex color by a, the color of z by d, and the
remaining third color by b. For every v in T, its clone is adjacent
to both the apex and z, so its clone has color b. Consequently every
cycle neighbor of a vertex in T avoids b.

## An odd arc of length at least five forces four colors

Let the odd arc have length L at least five, and list its vertices as

    s, v_1, v_2, ..., v_{L−1}, t.

The vertices v_2 through v_{L−2} belong to T. Every internal vertex
v_1 through v_{L−1} has a neighbor among these T vertices. At the two
ends this follows from the edges v_1−v_2 and v_{L−2}−v_{L−1}; in the
interior it follows because there are at least two consecutive T
vertices. Hence all internal vertices avoid b. Along the arc their
colors must alternate a and d.

The first internal vertex cannot have color a. If it did, its neighbor
s would avoid a and would also avoid d, since s is adjacent to z.
Therefore s would have color b, and v_2 would have color d. The clone
of v_1 is adjacent to s, v_2, and the apex, which would exhibit all
three colors b,d,a in its neighborhood. That is impossible. Thus
v_1 has color d. The same argument at the other end shows that
v_{L−1} has color d.

There are L−1 internal vertices, an even number. A sequence of an even
number of vertices properly alternating two colors has different
colors at its ends. We have proved that both ends have color d, a
contradiction. Therefore no three-coloring exists. The preliminary
four-color upper bound proves that the chromatic number is exactly four.

## An odd arc of length three admits an explicit three-coloring

Write the three-edge arc as

    s, x, y, t,

and let the other arc have even length E at least two. Use colors
0,1,2 as follows:

- give s and t color 0;
- give x color 1 and y color 2;
- along the even arc, give successive internal vertices colors
  2,0,2,0,...,2;
- give z color 2 and the apex color 0;
- give the clone y* color 2 and every other clone color 1.

The original cycle is properly colored, including both arc endpoints,
and z avoids its two neighbors. The exceptional clone y* has neighbors
x and t, with colors 1 and 0, and it has no edge to z because y is
adjacent to t in S. Its color 2 is therefore valid.

Every other clone has color 1. The only original of color 1 is x.
Only the clones of cycle neighbors of x could be adjacent to x. Those
neighbors are s and y: s has no clone, and y* is exactly the exception
already handled. Thus all other clones avoid color 1 in their original
neighborhoods. Any additional neighbor z has color 2, so those edges
are proper as well. Finally, every clone avoids the apex color 0.

This is a proper three-coloring. The retained odd cycle supplies the
matching lower bound, proving chromatic number exactly three.

## Exact classification of the proposed non-extension condition

For palette k=3, the proposed premise says that no one-coloring of T
extends to a two-coloring of C_n−S. The following classification accounts
for both vacuity and nonvacuity.

An arc of length L contributes to T its internal positions 2 through
L−2. These form a path with max(L−3,0) vertices. The two arcs contribute
disjoint path components. Hence T contains an edge exactly when at
least one arc has length at least five.

If T has an edge, T has no one-coloring, and the proposed non-extension
premise holds vacuously. If T has no edge, both arc lengths are at most
four. Since they are at least two and one is odd, their unordered pair
must be {2,3} or {3,4}.

For arc lengths {2,3}, T is empty. The graph C_n−S is a single edge
together with one isolated vertex, so the empty coloring extends to a
two-coloring. For arc lengths {3,4}, T is a single vertex, the middle
of the three-vertex path contributed by the even arc. Its unique
one-coloring extends by giving that path's two endpoints the other
color, and by two-coloring the separate edge from the three-edge arc.

Consequently:

| Arc lengths | Is T one-colorable? | Proposed non-extension premise | Output chi |
|---|---|---|---:|
| {2,3} | Yes; T is empty | False | 3 |
| {3,4} | Yes; T is one vertex | False | 3 |
| Odd arc 3, even arc at least 6 | No | True, vacuously | 3 |
| Odd arc at least 5, even arc at least 2 | No | True, vacuously | 4 |

The failures under the proposed premise are therefore exactly the
cycles with a three-edge odd arc and an even arc of length at least
six. This gives one such failure for every odd n at least nine.

Adding the extra requirement that T itself be one-colorable leaves
no instances satisfying the proposed premise anywhere in this family.
Thus that extra requirement eliminates these cycle counterexamples,
but supplies no successful cycle case and does not establish a general
repaired theorem.

## Boundary examples and label independence

- For C5, every independent pair has arc lengths {2,3}. Every output
  has chromatic number three, and the proposed premise is false.
- For C7, distance-two pairs have arc lengths {2,5} and yield chromatic
  number four. Distance-three pairs have arc lengths {3,4}, yield
  chromatic number three, and fail the proposed premise.
- For C9, distance-two pairs have arc lengths {2,7} and yield four
  colors; distance-three pairs have {3,6} and give the counterexample;
  distance-four pairs have {4,5} and yield four colors.

Every rotation and reflection merely relabels this construction.
The proof uses the two arc lengths rather than fixed vertex labels,
so it applies to all independent pairs and every orientation.

## Finite verification and scope

`verify_odd_cycle_partial_clone_classification.py` checks all independent
pairs on every odd cycle from C5 through C19, without quotienting by
rotations or reflections. It rebuilds every graph, verifies the explicit
three-coloring in the exceptional case, and uses a complete finite
three-color search in both cases. It separately checks the one-coloring
and precolor-extension classification. Any resource limit is a failure
of the checker, not a mathematical verdict. Its report is
`odd_cycle_partial_clone_classification_verified.json`.

An independent reviewer checked the general proof and repeated finite
checks using a separate coloring implementation. These checks support
the explicit proof; the universal assertion follows from the arguments
above. No Lean kernel verification of this cycle classification is
claimed. The theorem analyzes one construction and does not refute a
bare existential graph-order bound or R2.H2.
