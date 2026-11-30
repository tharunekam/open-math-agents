# A fifty-radius palette forces packing slack at least 384

## Result and status

In the current hypothetical 37-point K=61 configuration, suppose at least
fifty distinct radii have a full fan somewhere. Then the exact packing slack
satisfies

    F >= 384.

The current independently derived budget has G=F+2Z with Z>=0 and G<=266.
Consequently the palette of globally full radii has size at most **49**.

The short proof below does not assume any bound on the number of partial
dense classes. A separate exact integer dynamic program independently solves
the requested relaxation with at most four partial classes. Its minima for
total partial count J=0,1,2,3,4 are respectively

    384, 442, 500, 558, 616.

These are exact minima of the partition relaxation. No geometric realization
of an attaining partition is asserted. This note is an ordinary proof and
exact executable certificate; it has not been translated into Lean. No
accepted Lean module or active checker request is changed.

## 1. The actual local quantities

At an apex, the 630 triangles are partitioned into radius classes. A thin
class has size m between 1 and 12. A dense class has size m between 13 and
36; a full class has size 36. Write h for the number of dense classes, and
define the exact local losses

    Q = sum_(thin classes) m(12-m),
    D = sum_(dense classes) (36-m)(m+24),
    F_a = Q+D-36.

The sum of the F_a is the global F, and the sum of the h is K=61. These are
the same quantities as in `W08SaturatedFans-notes.md` and the pinned source
[PACKING_RESIDUAL.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round2/h1/PACKING_RESIDUAL.md),
Git blob `3c0f1e53f7d86fff36a023d01a977d5ab2175a77`.

Every globally full radius occurs at every apex with multiplicity at least
two. At its full apex this is immediate. At another apex, the full link
provides two triangles incident to the chord joining that point to the full
apex. Thus a palette of fifty globally full radii supplies at least fifty
local classes with size at least two at every apex.

At most h of those palette classes are dense. Therefore at least 50-h
are thin with sizes in {2,...,12}. This is true even if some of the h dense
classes are not in the palette. Crediting every dense class to the palette
only weakens the required number of known thin classes.

## 2. The general local palette bound

For a thin palette class, m>=2 implies

    m(12-m) >= 2(12-m).

The total mass of all thin classes is 630 minus the total dense mass.
Summing just over the known thin palette classes therefore gives

    Q >= 2[12(50-h) - (630 - sum_dense m)]
      = -60 - 24h + 2 sum_dense m.

For a dense size 13<=m<=36, the exact identity

    (36-m)(m+24) + 2(m-12)
      = 48 + (36-m)(m+22)
      >= 48

now yields

    F_a >= 48h - 96.                                     (1)

No partial class has been omitted or treated as free: its full exact loss
is retained. No assumption that all dense radii belong to the palette is
needed for the lower bound.

We also have F_a>=0 independently. If there is a partial dense class then
D>=59, so Q+D-36>=23. If every dense class is full, the thin mass is congruent
to 6 modulo12. Combining thin parts modulo12 never increases their minimum
loss, so Q>=6(12-6)=36. The needed elementary inequality, for 0<=a,b<=12, is

    a(12-a)+b(12-b) >= r(12-r),
    r=(a+b) mod12.

Its slack is 2ab when a+b<=12, or 2(12-a)(12-b) when a+b>=12.

## 3. The only exceptional case: two full dense classes

For h>=3, (1) already implies

    F_a >= 16(h-1),

since 48h-96 - 16(h-1) = 32h-80 >=0. For h=0 or h=1,
nonnegativity gives the same conclusion.

It remains to consider h=2. If either dense class is partial, its loss is
at least 59, because

    min_(13<=m<=35) (36-m)(m+24) = 59.

Then F_a>=59-36=23, which is stronger than the required16.

Suppose instead both dense classes are full. The remaining thin mass is
630-72=558, and at least48 thin classes must have size at least two. We claim
their total thin loss Q is at least52.

Assume Q<52. Every non12 thin part has size in {1,...,11} and contributes
at least11 to Q, so there are at most four such parts. Their total mass must
be congruent to6 modulo12. The only multisets of at most four parts in
{1,...,11} with that residue and total loss below52 are

| Non12 parts | Loss | Number of12 parts to reach558 | Classes of size at least2 |
|---|---:|---:|---:|
| {6} | 36 | 46 | 47 |
| {1,5} | 46 | 46 | 47 |
| {7,11} | 46 | 45 | 47 |

Each violates the requirement of at least48 classes of size at least two.
This small enumeration is independently replayed over all1365 multisets by
the audit script. It can also be seen directly: with four non12 parts, loss
below52 permits only sizes1 or11, whose possible sums are not6 modulo12;
the one-, two-, and three-part cases give exactly the displayed list.

Hence Q>=52 and

    F_a >=52-36=16.

The bound is attained as a local partition: forty-six thin classes of size12,
one of size2, and one of size4 have total mass558 and loss52.

Combining every case proves the universal local statement

    F_a >=16(h_a-1).                                     (2)

## 4. Sum over the configuration

There are37 apices and their dense counts sum to61. Summing (2), including
any apices with h=0, gives

    F >=16 sum_a(h_a-1)
      =16(61-37)
      =384.

Thus a palette of at least50 globally full radii is incompatible with

    G=F+2Z,       Z>=0,       G<=266.

The conclusion is L<=49. The proof uses the established K=61 and G budget;
it does not establish those preceding geometric premises itself.

## 5. Exact independent partition optimization

The executable `hosted/audit_palette_fifty.py` also solves the more detailed
optimization requested before the short proof was isolated.

For a local state (k,j), it fixes k full36 classes and j partial classes of
sizes13,...,35. It optimistically credits all of them to the palette, leaving
at least n=max(0,50-k-j) known thin classes of sizes2,...,12. Arbitrarily many
additional thin classes of sizes1,...,12 are allowed. This is a relaxation
of actual geometric color incidence, in the direction needed for a lower
bound.

The dynamic programs are:

* `mandatory[n][M]`: minimum loss of exactly n marked thin classes of total
  mass M, using parts2,...,12.
* `partial[j][M]`: minimum loss of exactly j partial dense classes of total
  mass M, using parts13,...,35.
* The remaining unmarked thin mass has exact minimum loss
  q(M mod12), where q(s)=s(12-s), by the elementary merging inequality above.

These tables enumerate every feasible local state with k<=17 and j<=4.
There are77 feasible states. Each minimum has a reconstructed partition
witness whose mass, number of palette classes, exact losses, and size ranges
are rechecked directly.

A second integer dynamic program combines exactly37 local states with
sum(k+j)=61 and sum(j)<=4. It preserves backpointers and independently
reconstructs an attaining state-count assignment for each total J. The
observed exact results are:

| Total partial classes J | Total full classes | Minimum F in the relaxation |
|---:|---:|---:|
| 0 | 61 | 384 |
| 1 | 60 | 442 |
| 2 | 59 | 500 |
| 3 | 58 | 558 |
| 4 | 57 | 616 |

The program also verifies the local certificate

    F_a >=16(k_a+j_a-1)+58j_a

on every one of those77 feasible states. Its sum is F>=384+58J, agreeing
with every independent aggregate minimum. The simpler proof of F>=384 in
Sections2-4 does not need the restriction J<=4.

At J=0, the attaining relaxed profile has thirteen apices with one full
class and twenty-four with two full classes. A one-full local witness has
one36 class, forty-nine12 classes, and one6 class, with F_a=0. The two-full
witness is the sharp partition in Section3, with F_a=16. This realizes
13*0+24*16=384 in the partition model.

For J=1,...,4, replace J of the one-full apices by a single partial class
of size35, forty-nine thin12 classes, and one thin7 class. Its loss is
59+35-36=58. The number of dense classes remains61, yielding the displayed
minima. These witnesses demonstrate optimization sharpness only; they are
not geometric point configurations.

## 6. Reproduction and evidence boundary

Run

    python research/math-fleet/recovery/20261130/hosted/audit_palette_fifty.py

The deterministic JSON output is preserved as
`hosted/palette-fifty-certificate.json`. The script uses only Python's
standard library and integer arithmetic, with no floating-point optimizer,
external package, input data, or file writes. The captured run exited0 in
approximately0.20 seconds.

The certificate contains the small three-survivor enumeration, all77 local
minimum partitions and linear-certificate slacks, and the five aggregate
minima with their exact witnesses. No Lean checking is claimed.

The bound cannot be strengthened to L<=48 from this local partition model
alone. For L=49 the same thirteen/ twenty-four split admits F_a=0 everywhere:
at a two-full apex, use two36 classes, forty-six12 classes, and one6 class.
That gives exactly49 classes, mass630, and thin loss36. This is another
partition-only feasibility statement, not a geometric construction.
