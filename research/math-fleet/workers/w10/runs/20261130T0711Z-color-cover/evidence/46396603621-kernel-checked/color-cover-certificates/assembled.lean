import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Color-cover extensions of simple graphs

The vertex type is V ⊕ Option J. Originals are Sum.inl v, clones
are Sum.inr (some j), and Sum.inr none is the apex.

Original-original adjacency is inherited from G. Clone j is adjacent
exactly to the originals in I j and to the apex. Clones are pairwise
nonadjacent, and the apex has no original neighbors.

The coloring equivalences include arbitrary vertex types, clone types,
palettes, and neighborhoods, including empty palettes and clone types.
Triangle-freeness is characterized separately.

These are research helpers. They do not prove the uniform adjacent-ratio
bound in Erdos1013 R2.H2 or the minimum-cover recurrence.
-/

universe u v w

namespace MathFleetColorCover

variable {V : Type u} {J : Type v}

/-- Adjacency for the color-cover extension. -/
def extensionAdj (G : SimpleGraph V) (I : J → Set V) :
    (V ⊕ Option J) → (V ⊕ Option J) → Prop
  | Sum.inl x, Sum.inl y => G.Adj x y
  | Sum.inl x, Sum.inr (some j) => x ∈ I j
  | Sum.inr (some j), Sum.inl x => x ∈ I j
  | Sum.inr (some _), Sum.inr none => True
  | Sum.inr none, Sum.inr (some _) => True
  | _, _ => False

/-- The graph obtained by adding independent clones and one apex. -/
def extension (G : SimpleGraph V) (I : J → Set V) :
    SimpleGraph (V ⊕ Option J) where
  Adj := extensionAdj G I
  symm := ⟨by
    intro x y h
    rcases x with x | (_ | i)
    · rcases y with y | (_ | j)
      · exact G.adj_symm h
      · exact False.elim h
      · exact h
    · rcases y with y | (_ | j)
      · exact False.elim h
      · exact False.elim h
      · trivial
    · rcases y with y | (_ | j)
      · exact h
      · trivial
      · exact False.elim h
    ⟩
  loopless := ⟨by
    rintro (x | (_ | j)) h
    · exact G.loopless.irrefl x h
    · exact h
    · exact h
    ⟩

/-- Assemble original, clone, and apex colors into one function. -/
def extensionColor {α : Type w}
    (c : V → α) (d : J → α) (a : α) :
    V ⊕ Option J → α
  | Sum.inl x => c x
  | Sum.inr none => a
  | Sum.inr (some j) => d j

/-- Restrict a coloring of the extension to the original vertices. -/
def restrictColoring (G : SimpleGraph V) (I : J → Set V)
    {α : Type w} (C : (extension G I).Coloring α) :
    G.Coloring α :=
  SimpleGraph.Coloring.mk (fun x => C (Sum.inl x)) (by
    intro x y h
    exact C.valid
      (show (extension G I).Adj (Sum.inl x) (Sum.inl y) from h))

/-- Construct a coloring from permissible clone and apex colors. -/
def extendColoring (G : SimpleGraph V) (I : J → Set V)
    {α : Type w} (c : G.Coloring α) (d : J → α) (a : α)
    (hA : ∀ j : J, d j ≠ a)
    (hI : ∀ j : J, ∀ x : V, x ∈ I j → c x ≠ d j) :
    (extension G I).Coloring α :=
  SimpleGraph.Coloring.mk (extensionColor c d a) (by
    rintro (x | (_ | i)) (y | (_ | j)) h
    · exact c.valid h
    · exact False.elim h
    · exact hI j x h
    · exact False.elim h
    · exact False.elim h
    · exact (hA j).symm
    · exact (hI i y h).symm
    · exact hA i
    · exact False.elim h)

/--
An extension coloring is equivalent to a proper base coloring,
an apex color, and an available color for every clone.
No finiteness or independence assumptions are needed.
-/
theorem coloring_exists_iff
    (G : SimpleGraph V) (I : J → Set V) (α : Type w) :
    Nonempty ((extension G I).Coloring α) ↔
      ∃ c : G.Coloring α, ∃ a : α,
        ∀ j : J, ∃ b : α,
          b ≠ a ∧ ∀ x : V, x ∈ I j → c x ≠ b := by
  constructor
  · rintro ⟨C⟩
    refine ⟨restrictColoring G I C, C (Sum.inr none), ?_⟩
    intro j
    refine ⟨C (Sum.inr (some j)), ?_, ?_⟩
    · exact C.valid
        (show (extension G I).Adj
          (Sum.inr (some j)) (Sum.inr none) from trivial)
    · intro x hx
      exact C.valid
        (show (extension G I).Adj
          (Sum.inl x) (Sum.inr (some j)) from hx)
  · rintro ⟨c, a, h⟩
    let d : J → α := fun j => Classical.choose (h j)
    refine ⟨extendColoring G I c d a ?_ ?_⟩
    · intro j
      exact (Classical.choose_spec (h j)).1
    · intro j x hx
      exact (Classical.choose_spec (h j)).2 x hx

/-- Exact noncolorability criterion for an arbitrary palette. -/
theorem not_coloring_exists_iff
    (G : SimpleGraph V) (I : J → Set V) (α : Type w) :
    ¬ Nonempty ((extension G I).Coloring α) ↔
      ∀ c : G.Coloring α, ∀ a : α,
        ∃ j : J, ∀ b : α, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b := by
  classical
  constructor
  · intro h c a
    by_contra hmiss
    have havailable :
        ∀ j : J, ∃ b : α,
          b ≠ a ∧ ∀ x : V, x ∈ I j → c x ≠ b := by
      intro j
      by_contra hnone
      apply hmiss
      refine ⟨j, ?_⟩
      intro b hb
      by_contra hnohit
      apply hnone
      refine ⟨b, hb, ?_⟩
      intro x hx hcx
      exact hnohit ⟨x, hx, hcx⟩
    exact h ((coloring_exists_iff G I α).mpr ⟨c, a, havailable⟩)
  · intro h hC
    rcases (coloring_exists_iff G I α).mp hC with ⟨c, a, havailable⟩
    obtain ⟨j, hj⟩ := h c a
    obtain ⟨b, hba, hb⟩ := havailable j
    obtain ⟨x, hx, hcx⟩ := hj b hba
    exact hb x hx hcx

/-- The finite-palette specialization of the coloring criterion. -/
theorem colorable_iff
    (G : SimpleGraph V) (I : J → Set V) (k : ℕ) :
    (extension G I).Colorable k ↔
      ∃ c : G.Coloring (Fin k), ∃ a : Fin k,
        ∀ j : J, ∃ b : Fin k,
          b ≠ a ∧ ∀ x : V, x ∈ I j → c x ≠ b :=
  coloring_exists_iff G I (Fin k)

/-- The exact finite color-cover criterion. -/
theorem not_colorable_iff
    (G : SimpleGraph V) (I : J → Set V) (k : ℕ) :
    ¬ (extension G I).Colorable k ↔
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b :=
  not_coloring_exists_iff G I (Fin k)

/-- One extra color suffices when the original palette is nonempty. -/
theorem colorable_succ
    (G : SimpleGraph V) (I : J → Set V)
    {k : ℕ} (hk : 0 < k) (hc : G.Colorable k) :
    (extension G I).Colorable (k + 1) := by
  rcases hc with ⟨c⟩
  let c' : G.Coloring (Fin (k + 1)) :=
    SimpleGraph.Coloring.mk (fun x => (c x).castSucc) (by
      intro x y h hEq
      exact c.valid h (Fin.castSucc_injective k hEq))
  let a : Fin k := ⟨0, hk⟩
  refine ⟨extendColoring G I c' (fun _ => Fin.last k) a.castSucc ?_ ?_⟩
  · intro j
    exact (Fin.castSucc_lt_last a).ne'
  · intro j x hx
    exact (Fin.castSucc_lt_last (c x)).ne

/-- The cover criterion characterizes chromatic number k+1. -/
theorem chromaticNumber_eq_succ_iff
    (G : SimpleGraph V) (I : J → Set V)
    {k : ℕ} (hk : 0 < k) (hc : G.Colorable k) :
    (extension G I).chromaticNumber = (k : ℕ∞) + 1 ↔
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b := by
  rw [SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  constructor
  · intro h
    exact (not_colorable_iff G I k).mp h.2
  · intro h
    exact ⟨colorable_succ G I hk hc, (not_colorable_iff G I k).mpr h⟩

/-- Independent clone neighborhoods preserve triangle-freeness. -/
theorem cliqueFree_three
    (G : SimpleGraph V) (I : J → Set V)
    (hG : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j)) :
    (extension G I).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
    SimpleGraph.is3Clique_iff.mp hs
  rcases x with x | (_ | i) <;>
    rcases y with y | (_ | j) <;>
      rcases z with z | (_ | l) <;>
        simp only [extension, extensionAdj] at hxy hxz hyz
  · exact hG {x, y, z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  · exact hI l hxz hyz (G.ne_of_adj hxy) hxy
  · exact hI j hxy hyz (G.ne_of_adj hxz) hxz
  · exact hI i hxy hxz (G.ne_of_adj hyz) hyz

/-- Triangle-freeness is exactly characterized by the base and neighborhoods. -/
theorem cliqueFree_three_iff
    (G : SimpleGraph V) (I : J → Set V) :
    (extension G I).CliqueFree 3 ↔
      G.CliqueFree 3 ∧ ∀ j : J, G.IsIndepSet (I j) := by
  classical
  constructor
  · intro h
    constructor
    · intro s hs
      obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
        SimpleGraph.is3Clique_iff.mp hs
      exact h {Sum.inl x, Sum.inl y, Sum.inl z}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
    · intro j x hx y hy hne hxy
      exact h {Sum.inl x, Sum.inl y, Sum.inr (some j)}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx, hy⟩)
  · rintro ⟨hG, hI⟩
    exact cliqueFree_three G I hG hI

end MathFleetColorCover


/-!
# Reverse color-cover decomposition around a vertex

The originals lie outside the chosen vertex's closed neighborhood,
the clones are its neighbors, and the apex is that vertex.
An independent neighborhood gives an exact graph isomorphism.
The partition and cardinal identity need no independence assumption.
The chromatic bridge explicitly assumes colorability after vertex deletion.
-/

namespace MathFleetColorCover

universe u_d

variable {V : Type u_d}

/-- Original vertices outside the closed neighborhood. -/
abbrev OriginalAt (G : SimpleGraph V) (a : V) : Type u_d :=
  {x : V // x ≠ a ∧ ¬ G.Adj a x}

/-- Clone vertices are the neighbors of the apex. -/
abbrev CloneAt (G : SimpleGraph V) (a : V) : Type u_d :=
  {x : V // G.Adj a x}

/-- The base induced outside the closed neighborhood. -/
def baseAt (G : SimpleGraph V) (a : V) :
    SimpleGraph (OriginalAt G a) :=
  G.comap (fun x : OriginalAt G a => x.val)

/-- The original neighbors of each clone. -/
def neighborhoodsAt (G : SimpleGraph V) (a : V) :
    CloneAt G a → Set (OriginalAt G a) :=
  fun j => {x | G.Adj x.val j.val}

/-- The canonical map from the partition to the original vertices. -/
def vertexForwardAt (G : SimpleGraph V) (a : V) :
    OriginalAt G a ⊕ Option (CloneAt G a) → V
  | Sum.inl x => x.val
  | Sum.inr none => a
  | Sum.inr (some j) => j.val

/-- Classify a vertex as apex, clone, or original, in that order. -/
noncomputable def vertexInverseAt (G : SimpleGraph V) (a : V) :
    V → OriginalAt G a ⊕ Option (CloneAt G a) := by
  classical
  exact fun x =>
    if hx : x = a then
      Sum.inr none
    else if ha : G.Adj a x then
      Sum.inr (some ⟨x, ha⟩)
    else
      Sum.inl ⟨x, hx, ha⟩

/-- The vertex partition is an equivalence for every graph. -/
noncomputable def vertexEquivAt (G : SimpleGraph V) (a : V) :
    (OriginalAt G a ⊕ Option (CloneAt G a)) ≃ V where
  toFun := vertexForwardAt G a
  invFun := vertexInverseAt G a
  left_inv := by
    rintro (x | (_ | j))
    · simp [vertexForwardAt, vertexInverseAt,
        x.property.1, x.property.2]
    · simp [vertexForwardAt, vertexInverseAt]
    · simp [vertexForwardAt, vertexInverseAt,
        (G.ne_of_adj j.property).symm, j.property]
  right_inv := by
    intro x
    by_cases hx : x = a
    · subst x
      simp [vertexInverseAt, vertexForwardAt]
    · by_cases ha : G.Adj a x
      · simp [vertexInverseAt, vertexForwardAt, hx, ha]
      · simp [vertexInverseAt, vertexForwardAt, hx, ha]

/-- An independent neighborhood makes the partition a graph isomorphism. -/
noncomputable def decompositionIso
    (G : SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) :
    extension (baseAt G a) (neighborhoodsAt G a) ≃g G where
  toEquiv := vertexEquivAt G a
  map_rel_iff' := by
    intro x y
    change
      G.Adj (vertexForwardAt G a x) (vertexForwardAt G a y) ↔
        (extension (baseAt G a) (neighborhoodsAt G a)).Adj x y
    rcases x with x | (_ | i)
    · rcases y with y | (_ | j)
      · change G.Adj x.val y.val ↔ G.Adj x.val y.val
        rfl
      · change G.Adj x.val a ↔ False
        exact ⟨fun h => x.property.2 h.symm, False.elim⟩
      · change G.Adj x.val j.val ↔ G.Adj x.val j.val
        rfl
    · rcases y with y | (_ | j)
      · change G.Adj a y.val ↔ False
        exact ⟨fun h => y.property.2 h, False.elim⟩
      · change G.Adj a a ↔ False
        exact ⟨fun h => G.loopless.irrefl a h, False.elim⟩
      · change G.Adj a j.val ↔ True
        exact ⟨fun _ => trivial, fun _ => j.property⟩
    · rcases y with y | (_ | j)
      · change G.Adj i.val y.val ↔ G.Adj y.val i.val
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · change G.Adj i.val a ↔ True
        exact ⟨fun _ => trivial, fun _ => i.property.symm⟩
      · change G.Adj i.val j.val ↔ False
        exact ⟨
          fun h => hN i.property j.property (G.ne_of_adj h) h,
          False.elim⟩

/-- Every graph with an independent apex neighborhood has the decomposition. -/
theorem decomposition_iso
    (G : SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) :
    Nonempty
      (extension (baseAt G a) (neighborhoodsAt G a) ≃g G) :=
  ⟨decompositionIso G a hN⟩

/-- Transport the available-color criterion to the original graph. -/
theorem colorable_at_iff
    (G : SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : ℕ) :
    G.Colorable k ↔
      ∃ c : (baseAt G a).Coloring (Fin k), ∃ b : Fin k,
        ∀ j : CloneAt G a, ∃ d : Fin k,
          d ≠ b ∧
            ∀ x : OriginalAt G a,
              x ∈ neighborhoodsAt G a j → c x ≠ d := by
  exact
    (SimpleGraph.colorable_congr (decompositionIso G a hN)).symm.trans
      (colorable_iff (baseAt G a) (neighborhoodsAt G a) k)

/-- Transport the exact cover condition to the original graph. -/
theorem not_colorable_at_iff
    (G : SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : ℕ) :
    ¬ G.Colorable k ↔
      ∀ c : (baseAt G a).Coloring (Fin k), ∀ b : Fin k,
        ∃ j : CloneAt G a, ∀ d : Fin k, d ≠ b →
          ∃ x : OriginalAt G a,
            x ∈ neighborhoodsAt G a j ∧ c x = d := by
  constructor
  · intro h
    apply (not_colorable_iff (baseAt G a) (neighborhoodsAt G a) k).mp
    intro hExtension
    exact h
      ((SimpleGraph.colorable_congr (decompositionIso G a hN)).mp
        hExtension)
  · intro h hColorable
    exact
      (not_colorable_iff (baseAt G a) (neighborhoodsAt G a) k).mpr h
        ((SimpleGraph.colorable_congr (decompositionIso G a hN)).mpr
          hColorable)

/-- Exact finite cardinal bookkeeping, without independence assumptions. -/
theorem card_decomposition
    (G : SimpleGraph V) (a : V)
    [Fintype V]
    [Fintype (OriginalAt G a)]
    [Fintype (CloneAt G a)] :
    Fintype.card V =
      Fintype.card (OriginalAt G a) +
        Fintype.card (CloneAt G a) + 1 := by
  simpa only [Fintype.card_sum, Fintype.card_option, Nat.add_assoc] using
    (Fintype.card_congr (vertexEquivAt G a)).symm

/--
The closed-neighborhood complement has chromatic number k+1 when
the full graph is not (k+1)-colorable, deletion of the apex is
(k+1)-colorable, its neighborhood is independent, and k is positive.
-/
theorem base_chromaticNumber_eq_of_vertex_critical
    (G : SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a))
    {k : ℕ} (hk : 0 < k)
    (hG : ¬ G.Colorable (k + 1))
    (hdelete : (G.induce {x : V | x ≠ a}).Colorable (k + 1)) :
    (baseAt G a).chromaticNumber = (k : ℕ∞) + 1 := by
  have hbase : (baseAt G a).Colorable (k + 1) := by
    rcases hdelete with ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun x : OriginalAt G a => c ⟨x.val, x.property.1⟩) ?_⟩
    intro x y h
    exact c.valid h
  have hnotbase : ¬ (baseAt G a).Colorable k := by
    intro hc
    have hExtension :
        (extension (baseAt G a) (neighborhoodsAt G a)).Colorable
          (k + 1) :=
      colorable_succ (baseAt G a) (neighborhoodsAt G a) hk hc
    exact hG
      ((SimpleGraph.colorable_congr (decompositionIso G a hN)).mp
        hExtension)
  exact
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨hbase, hnotbase⟩

end MathFleetColorCover


/-!
# Extracting vertex criticality from finite order minimality

The minimality hypothesis below is explicit: every triangle-free
graph on a strictly smaller finite vertex set is colorable with
the stated palette.

This is not identified with minimality in `Erdos1013.h3`.
That correspondence remains a separate obligation.
-/

namespace MathFleetColorCover

universe u_m

variable {V : Type u_m}

/--
Strict finite order minimality supplies a coloring after deletion
of any specified vertex.

The hypothesis says that every triangle-free graph on `Fin n`
with `n < card V` is `k`-colorable. No noncolorability assumption
on `G` itself is needed for this implication.
-/
theorem deletion_colorable_of_order_minimality
    (G : SimpleGraph V) (a : V)
    [Fintype V]
    (k : ℕ)
    (htriangle : G.CliqueFree 3)
    (hsmall :
      ∀ n : ℕ, n < Fintype.card V →
        ∀ H : SimpleGraph (Fin n),
          H.CliqueFree 3 → H.Colorable k) :
    (G.induce {x : V | x ≠ a}).Colorable k := by
  classical
  let D : SimpleGraph {x : V // x ≠ a} :=
    G.induce {x : V | x ≠ a}
  let n : ℕ := Fintype.card {x : V // x ≠ a}
  let H : SimpleGraph (Fin n) := D.overFin (n := n) rfl
  let e : D ≃g H := D.overFinIso (n := n) rfl
  have hn : n < Fintype.card V :=
    Fintype.card_subtype_lt
      (p := fun x : V => x ≠ a) (x := a) (fun h => h rfl)
  have hD : D.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
      SimpleGraph.is3Clique_iff.mp hs
    exact htriangle {x.val, y.val, z.val}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  have hH : H.CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩ hD
  have hHcolor : H.Colorable k := hsmall n hn H hH
  exact (SimpleGraph.colorable_congr e).mpr hHcolor

/--
For a finite triangle-free graph that is not `(k+1)`-colorable
but whose strictly smaller triangle-free graphs are all
`(k+1)`-colorable, deleting any closed neighborhood leaves
a base with chromatic number exactly `k+1`, provided `k>0`.

The graph's strict order minimality is retained as an explicit
hypothesis. No catalog minimum or asymptotic statement is assumed
to satisfy it.
-/
theorem base_chromaticNumber_eq_of_order_minimality
    (G : SimpleGraph V) (a : V)
    [Fintype V]
    {k : ℕ} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hsmall :
      ∀ n : ℕ, n < Fintype.card V →
        ∀ H : SimpleGraph (Fin n),
          H.CliqueFree 3 → H.Colorable (k + 1)) :
    (baseAt G a).chromaticNumber = (k : ℕ∞) + 1 := by
  exact
    base_chromaticNumber_eq_of_vertex_critical G a
      (G.isIndepSet_neighborSet_of_triangleFree htriangle a)
      hk hnot
      (deletion_colorable_of_order_minimality G a
        (k + 1) htriangle hsmall)

end MathFleetColorCover


/-!
# Exact chromatic extraction and finite order minimality

The prefix construction and one-step coloring argument are adapted
from the accepted repository proof
`proofs/Erdos1013.erdos_1013.parts.ii.R2.H1.lean`,
Git blob `37eb99e44530cb498595f9499bad56b0913eef81`.

A graph that is not `k`-colorable, for `k >= 1`, has an edge-subgraph
on the same finite vertex set with chromatic number exactly `k+1`.
Take the first vertex prefix that ceases to be `k`-colorable.
Its predecessor is `k`-colorable, and adding one vertex's edges
requires at most one extra color.

Consequently, a lower order bound for triangle-free graphs of
exact chromatic number `k+1` rules out every smaller triangle-free
graph that is not `k`-colorable.

No catalog theorem is imported or assumed here.
-/

namespace MathFleetColorCover

/--
Keep precisely the edges whose two endpoint indices are below `j`.
All vertices remain present, including isolated vertices outside
the prefix.
-/
def chromaticPrefix {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) :
    SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ x.val < j ∧ y.val < j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/--
A finite graph that is not `k`-colorable, for `k >= 1`, contains
an edge-subgraph on the same vertices of exact chromatic number
`k+1`.
-/
theorem exists_exact_successor_subgraph
    {n : ℕ} (G : SimpleGraph (Fin n))
    (k : ℕ) (hk : 1 ≤ k) (hnot : ¬ G.Colorable k) :
    ∃ H : SimpleGraph (Fin n),
      H ≤ G ∧ H.chromaticNumber = (k : ℕ∞) + 1 := by
  classical
  have hprefix_le : ∀ j : ℕ, chromaticPrefix G j ≤ G := by
    intro j x y h
    exact h.1
  have hprefix_end : chromaticPrefix G n = G := by
    ext x y
    change
      (G.Adj x y ∧ x.val < n ∧ y.val < n) ↔ G.Adj x y
    exact ⟨fun h => h.1, fun h => ⟨h, x.isLt, y.isLt⟩⟩
  have hzero_one : (chromaticPrefix G 0).Colorable 1 := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    intro x y h
    exact False.elim ((Nat.not_lt_zero x.val) h.2.1)
  have hzero : (chromaticPrefix G 0).Colorable k :=
    SimpleGraph.Colorable.mono hk hzero_one
  have hstep :
      ∀ j : ℕ, (chromaticPrefix G j).Colorable k →
        (chromaticPrefix G (j + 1)).Colorable (k + 1) := by
    intro j h
    rcases h with ⟨C⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun x =>
        if x.val = j then Fin.last k else (C x).castSucc) ?_⟩
    intro x y hxy
    obtain ⟨hG, hx, hy⟩ := hxy
    by_cases hx' : x.val = j
    · by_cases hy' : y.val = j
      · exact False.elim
          ((G.ne_of_adj hG) (Fin.ext (hx'.trans hy'.symm)))
      · rw [if_pos hx', if_neg hy']
        exact (Fin.castSucc_lt_last _).ne'
    · by_cases hy' : y.val = j
      · rw [if_neg hx', if_pos hy']
        exact (Fin.castSucc_lt_last _).ne
      · rw [if_neg hx', if_neg hy']
        intro heq
        exact C.valid
          (show (chromaticPrefix G j).Adj x y from
            ⟨hG,
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) hx',
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hy) hy'⟩)
          (Fin.castSucc_injective k heq)
  have hex : ∃ j : ℕ, ¬ (chromaticPrefix G j).Colorable k := by
    refine ⟨n, ?_⟩
    simpa only [hprefix_end] using hnot
  let j : ℕ := Nat.find hex
  have hj : ¬ (chromaticPrefix G j).Colorable k :=
    Nat.find_spec hex
  have hj_ne_zero : j ≠ 0 := by
    intro h
    apply hj
    simpa only [h] using hzero
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne_zero
  have hprevious : (chromaticPrefix G (j - 1)).Colorable k := by
    by_contra hp
    exact Nat.find_min hex
      (show j - 1 < Nat.find hex from
        Nat.sub_lt hj_pos Nat.zero_lt_one) hp
  have hcurrent : (chromaticPrefix G j).Colorable (k + 1) := by
    simpa only [Nat.sub_add_cancel hj_pos] using
      hstep (j - 1) hprevious
  refine ⟨chromaticPrefix G j, hprefix_le j, ?_⟩
  exact
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨hcurrent, hj⟩

/--
A lower order bound for exact `(k+1)`-chromatic triangle-free graphs
implies that every smaller triangle-free graph is `k`-colorable.

The bound need not be attained for this implication.
-/
theorem smaller_colorable_of_exact_order_bound
    (k M : ℕ) (hk : 1 ≤ k)
    (hbound :
      ∀ n : ℕ, ∀ H : SimpleGraph (Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = (k : ℕ∞) + 1 →
            M ≤ n) :
    ∀ n : ℕ, n < M →
      ∀ H : SimpleGraph (Fin n),
        H.CliqueFree 3 → H.Colorable k := by
  classical
  intro n hn H htriangle
  by_contra hnot
  obtain ⟨K, hKH, hKchromatic⟩ :=
    exists_exact_successor_subgraph H k hk hnot
  have hM : M ≤ n :=
    hbound n K (htriangle.anti hKH) hKchromatic
  exact (not_lt_of_ge hM) hn

universe u_e

variable {V : Type u_e}

/--
Exact order minimality at chromatic number `k+2` supplies the
strict smaller-order colorability premise needed by the reverse
decomposition.

Together with noncolorability of `G` in `k+1` colors, this proves
that its closed-neighborhood complement has chromatic number
exactly `k+1`.

The exact successor `k+2` in the order hypothesis is written as
`((k+1 : Nat) : ENat) + 1` to match the extraction theorem directly.
-/
theorem base_chromaticNumber_eq_of_exact_order_minimality
    (G : SimpleGraph V) (a : V)
    [Fintype V]
    {k : ℕ} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hbound :
      ∀ n : ℕ, ∀ H : SimpleGraph (Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1 →
            Fintype.card V ≤ n) :
    (baseAt G a).chromaticNumber = (k : ℕ∞) + 1 := by
  have hsmall :
      ∀ n : ℕ, n < Fintype.card V →
        ∀ H : SimpleGraph (Fin n),
          H.CliqueFree 3 → H.Colorable (k + 1) :=
    smaller_colorable_of_exact_order_bound
      (k + 1) (Fintype.card V) (Nat.succ_pos k) hbound
  exact
    base_chromaticNumber_eq_of_order_minimality
      G a hk htriangle hnot hsmall

end MathFleetColorCover


/-!
# The literal finite chromatic minimum

This corollary states the finite minimum directly in its hypothesis.
It introduces no renamed copy of the catalog's `h3` function.

Correspondence with the separately pinned catalog declaration is
a source-identity observation. This file does not import or invoke
that declaration.
-/

namespace MathFleetColorCover

universe u_l

variable {V : Type u_l}

/--
For a triangle-free graph whose order is the literal minimum
order of a triangle-free graph of chromatic number `k+2`,
noncolorability in `k+1` colors implies that the complement
of every closed neighborhood has chromatic number `k+1`,
provided `k>0`.

All graph, palette, positivity, and minimum hypotheses are
explicit. The cardinal minimum is written directly as a
natural-number infimum.
-/
theorem base_chromaticNumber_eq_of_literal_minimum
    (G : SimpleGraph V) (a : V)
    [Fintype V]
    {k : ℕ} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (horder :
      Fintype.card V =
        sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1}) :
    (baseAt G a).chromaticNumber = (k : ℕ∞) + 1 := by
  apply
    base_chromaticNumber_eq_of_exact_order_minimality
      G a hk htriangle hnot
  intro n H hH hchromatic
  rw [horder]
  exact Nat.sInf_le ⟨H, hH, hchromatic⟩

end MathFleetColorCover


/-!
# Full-neighborhood color covers

The cover statement needs only exact finite chromatic number.
The extension's one-extra-color upper bound additionally uses
a positive palette. Triangle-freeness is only needed later for
independence of the neighborhoods, not for chromatic increase.
-/

namespace MathFleetColorCover

universe u_n

variable {V : Type u_n}

/--
Every optimal finite coloring has a neighborhood displaying all
colors other than any specified apex color.
-/
theorem full_neighborhood_cover
    (G : SimpleGraph V)
    {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
      ∃ v : V, ∀ b : Fin k, b ≠ a →
        ∃ x : V, x ∈ G.neighborSet v ∧ c x = b := by
  classical
  have hc : G.Colorable k :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp
      (le_of_eq hchromatic)
  have hsurj :
      ∀ C : G.Coloring (Fin k), Function.Surjective C :=
    (SimpleGraph.chromaticNumber_eq_iff_forall_surjective hc).mp
      hchromatic
  intro c a
  by_contra hcover
  have hmissing :
      ∀ v : V, ∃ b : Fin k, b ≠ a ∧
        ∀ x : V, G.Adj v x → c x ≠ b := by
    intro v
    by_contra hv
    apply hcover
    refine ⟨v, ?_⟩
    intro b hb
    by_contra hnone
    apply hv
    refine ⟨b, hb, ?_⟩
    intro x hx heq
    exact hnone ⟨x, hx, heq⟩
  choose d hd havoid using hmissing
  let cnew : G.Coloring (Fin k) :=
    SimpleGraph.Coloring.mk
      (fun v => if c v = a then d v else c v) (by
        intro v w hvw
        by_cases hv : c v = a
        · by_cases hw : c w = a
          · exact False.elim ((c.valid hvw) (hv.trans hw.symm))
          · simp only [if_pos hv, if_neg hw]
            exact fun h => havoid v w hvw h.symm
        · by_cases hw : c w = a
          · simp only [if_neg hv, if_pos hw]
            exact havoid w v hvw.symm
          · simpa only [if_neg hv, if_neg hw] using c.valid hvw)
  obtain ⟨v, hv⟩ := hsurj cnew a
  change (if c v = a then d v else c v) = a at hv
  by_cases h : c v = a
  · rw [if_pos h] at hv
    exact hd v hv
  · rw [if_neg h] at hv
    exact h hv

/--
Full neighborhood cloning raises any positive finite chromatic
number by exactly one. No triangle-free or finite-vertex
hypothesis is required for this chromatic statement.
-/
theorem full_neighborhood_extension
    (G : SimpleGraph V)
    {k : ℕ}
    (hk : 0 < k)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    (extension G (fun v : V => G.neighborSet v)).chromaticNumber =
      (k : ℕ∞) + 1 := by
  have hc : G.Colorable k :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp
      (le_of_eq hchromatic)
  exact
    (chromaticNumber_eq_succ_iff G
      (fun v : V => G.neighborSet v) hk hc).mpr
        (full_neighborhood_cover G hchromatic)

end MathFleetColorCover



/-!
# Finite indexed independent covers and their infimum

The palette remains an explicit parameter. The natural-number
infimum is only asserted to be an attained minimum after an
actual finite independent cover has been constructed.
-/

namespace MathFleetColorCover

universe u_c v_c

variable {V : Type u_c}

/-- The complete color-cover requirement for an indexed family. -/
def Covers (G : SimpleGraph V) {J : Type v_c}
    (I : J → Set V) (k : ℕ) : Prop :=
  ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
    ∃ j : J, ∀ b : Fin k, b ≠ a →
      ∃ x : V, x ∈ I j ∧ c x = b

/-- Existence of an independent color cover with exactly m indices. -/
def HasIndependentCover (G : SimpleGraph V) (k m : ℕ) : Prop :=
  ∃ I : Fin m → Set V,
    (∀ j : Fin m, G.IsIndepSet (I j)) ∧ Covers G I k

/--
The infimum of finite independent cover sizes.
Nonemptiness is proved explicitly before any attainment theorem.
-/
noncomputable def tau (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | HasIndependentCover G k m}

/--
Full neighborhood cloning, reindexed onto Fin(card V), gives a
finite independent cover of every finite triangle-free graph at
its exact chromatic number. This includes the empty k=0 case.
-/
theorem independent_cover_card
    (G : SimpleGraph V)
    [Fintype V]
    {k : ℕ}
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    HasIndependentCover G k (Fintype.card V) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun j => G.neighborSet (e.symm j), ?_, ?_⟩
  · intro j
    exact G.isIndepSet_neighborSet_of_triangleFree htriangle (e.symm j)
  · intro c a
    obtain ⟨v, hv⟩ := full_neighborhood_cover G hchromatic c a
    refine ⟨e v, ?_⟩
    intro b hb
    obtain ⟨x, hx, hcx⟩ := hv b hb
    refine ⟨x, ?_, hcx⟩
    simpa only [Equiv.symm_apply_apply] using hx

/-- Each explicit independent cover bounds the finite cover infimum. -/
theorem tau_le_of_independent_cover
    (G : SimpleGraph V)
    {k m : ℕ}
    (hcover : HasIndependentCover G k m) :
    tau G k ≤ m := by
  exact Nat.sInf_le hcover

/--
The independent cover infimum is attained for a finite
triangle-free graph at its exact chromatic number.
-/
theorem independent_cover_at_tau
    (G : SimpleGraph V)
    [Fintype V]
    {k : ℕ}
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    HasIndependentCover G k (tau G k) := by
  have hnonempty :
      {m : ℕ | HasIndependentCover G k m}.Nonempty :=
    ⟨Fintype.card V,
      independent_cover_card G htriangle hchromatic⟩
  exact Nat.sInf_mem hnonempty

/-- The attained finite independent cover minimum is at most the base order. -/
theorem tau_le_card
    (G : SimpleGraph V)
    [Fintype V]
    {k : ℕ}
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    tau G k ≤ Fintype.card V :=
  tau_le_of_independent_cover G
    (independent_cover_card G htriangle hchromatic)

end MathFleetColorCover



/-!
# Finite transports and positive chromatic witnesses

These statements transport actual cover families rather than
assuming invariance of the cover infimum. Positive triangle-free
chromatic witnesses are built inductively from the checked full
neighborhood extension, using only the current imports.
-/

namespace MathFleetColorCover

universe u_t v_t w_t

variable {V : Type u_t} {W : Type v_t} {J : Type w_t}

/-- Reindex any finite independent cover family onto Fin(card J). -/
theorem independent_cover_of_finite_family
    (G : SimpleGraph V)
    (I : J → Set V)
    [Fintype J]
    {k : ℕ}
    (hindependent : ∀ j : J, G.IsIndepSet (I j))
    (hcover : Covers G I k) :
    HasIndependentCover G k (Fintype.card J) := by
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  refine ⟨fun j => I (e.symm j), ?_, ?_⟩
  · intro j
    exact hindependent (e.symm j)
  · intro c a
    obtain ⟨j, hj⟩ := hcover c a
    refine ⟨e j, ?_⟩
    intro b hb
    obtain ⟨x, hx, hcx⟩ := hj b hb
    refine ⟨x, ?_, hcx⟩
    simpa only [Equiv.symm_apply_apply] using hx

/-- A graph isomorphism transports each explicit independent cover. -/
theorem independent_cover_map_iso
    (G : SimpleGraph V)
    (H : SimpleGraph W)
    (e : G ≃g H)
    {k m : ℕ}
    (hcover : HasIndependentCover G k m) :
    HasIndependentCover H k m := by
  rcases hcover with ⟨I, hindependent, hC⟩
  refine ⟨fun j => {x | e.symm x ∈ I j}, ?_, ?_⟩
  · intro j x hx y hy hxy hadj
    apply hindependent j hx hy
    · intro heq
      apply hxy
      have he := congrArg e heq
      simpa only [RelIso.apply_symm_apply] using he
    · exact e.symm.toHom.map_adj hadj
  · intro c a
    obtain ⟨j, hj⟩ := hC (c.comp e.toHom) a
    refine ⟨j, ?_⟩
    intro b hb
    obtain ⟨x, hx, hcx⟩ := hj b hb
    refine ⟨e x, ?_, hcx⟩
    change e.symm (e x) ∈ I j
    simpa only [RelIso.symm_apply_apply] using hx

/--
There is a finite triangle-free graph of every positive chromatic
number. The successor-indexed statement includes the one-color
base case and requires no external existence theorem.
-/
theorem triangle_free_exact_witness
    (k : ℕ) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧
        G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by
  classical
  induction k with
  | zero =>
      refine ⟨1, ⊥, SimpleGraph.cliqueFree_bot (by decide), ?_⟩
      simpa using (SimpleGraph.chromaticNumber_bot (V := Fin 1))
  | succ k ih =>
      obtain ⟨n, G, htriangle, hchromatic⟩ := ih
      let H : SimpleGraph (Fin n ⊕ Option (Fin n)) :=
        extension G (fun v : Fin n => G.neighborSet v)
      have hHtriangle : H.CliqueFree 3 :=
        cliqueFree_three G (fun v : Fin n => G.neighborSet v)
          htriangle
          (fun v => G.isIndepSet_neighborSet_of_triangleFree htriangle v)
      have hHchromatic :
          H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1 :=
        full_neighborhood_extension G (Nat.succ_pos k) hchromatic
      let N : ℕ := Fintype.card (Fin n ⊕ Option (Fin n))
      let F : SimpleGraph (Fin N) := H.overFin (n := N) rfl
      let e : H ≃g F := H.overFinIso (n := N) rfl
      refine ⟨N, F, ?_, ?_⟩
      · exact SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩ hHtriangle
      · rw [← SimpleGraph.chromaticNumber_congr e]
        simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
          hHchromatic

end MathFleetColorCover



/-!
# The literal finite minimum-cover recurrence

Both natural-number minima are attained using explicit nonempty
sets. The statement retains its positive shifted index, so its
base chromatic number is at least two.

This theorem uses the complete finite-order defining set directly.
It does not introduce another h3 definition or claim an imported
catalog declaration has been compiled.
-/

namespace MathFleetColorCover

/--
For base palette k+1 with k>0, the minimum order of a triangle-free
graph of chromatic number k+2 equals one plus the minimum of
base order plus attained independent cover size.
-/
theorem literal_minimum_cover_recurrence
    {k : ℕ}
    (hk : 0 < k) :
    (sInf {n : ℕ |
      ∃ H : SimpleGraph (Fin n),
        H.CliqueFree 3 ∧
          H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1}) =
      1 + sInf {m : ℕ |
        ∃ n : ℕ, ∃ F : SimpleGraph (Fin n),
          F.CliqueFree 3 ∧
            F.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) ∧
              m = n + tau F (k + 1)} := by
  classical
  let Orders : Set ℕ :=
    {n : ℕ |
      ∃ H : SimpleGraph (Fin n),
        H.CliqueFree 3 ∧
          H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1}
  let Costs : Set ℕ :=
    {m : ℕ |
      ∃ n : ℕ, ∃ F : SimpleGraph (Fin n),
        F.CliqueFree 3 ∧
          F.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) ∧
            m = n + tau F (k + 1)}
  change sInf Orders = 1 + sInf Costs
  have hOrders : Orders.Nonempty := by
    obtain ⟨n, H, htriangle, hchromatic⟩ :=
      triangle_free_exact_witness (k + 1)
    refine ⟨n, H, htriangle, ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one] using hchromatic
  have hCosts : Costs.Nonempty := by
    obtain ⟨n, F, htriangle, hchromatic⟩ :=
      triangle_free_exact_witness k
    exact ⟨n + tau F (k + 1), n, F,
      htriangle, hchromatic, rfl⟩
  apply Nat.le_antisymm
  · obtain ⟨n, F, htriangle, hchromatic, hcost⟩ :=
      Nat.sInf_mem hCosts
    obtain ⟨I, hindependent, hcover⟩ :=
      independent_cover_at_tau F htriangle hchromatic
    let E :
        SimpleGraph (Fin n ⊕ Option (Fin (tau F (k + 1)))) :=
      extension F I
    have hEtriangle : E.CliqueFree 3 :=
      cliqueFree_three F I htriangle hindependent
    have hFcolorable : F.Colorable (k + 1) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp
        (le_of_eq hchromatic)
    have hEchromatic :
        E.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1 :=
      (chromaticNumber_eq_succ_iff F I
        (Nat.succ_pos k) hFcolorable).mpr hcover
    let N : ℕ :=
      Fintype.card (Fin n ⊕ Option (Fin (tau F (k + 1))))
    let H : SimpleGraph (Fin N) := E.overFin (n := N) rfl
    let e : E ≃g H := E.overFinIso (n := N) rfl
    have hHtriangle : H.CliqueFree 3 :=
      SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩ hEtriangle
    have hHchromatic :
        H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1 :=
      (SimpleGraph.chromaticNumber_congr e).symm.trans hEchromatic
    have hminimum : sInf Orders ≤ N :=
      Nat.sInf_le ⟨H, hHtriangle, hHchromatic⟩
    have hN : N = n + tau F (k + 1) + 1 := by
      simp only [N, Fintype.card_sum, Fintype.card_option,
        Fintype.card_fin, Nat.add_assoc]
    calc
      sInf Orders ≤ N := hminimum
      _ = 1 + sInf Costs := by
        rw [hN, hcost]
        exact Nat.add_comm _ _
  · obtain ⟨G, hGtriangle, hGchromatic⟩ :=
      Nat.sInf_mem hOrders
    have hGnot : ¬ G.Colorable (k + 1) :=
      (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp
        hGchromatic).2
    have hnonempty : Nonempty (Fin (sInf Orders)) := by
      apply not_isEmpty_iff.mp
      intro hempty
      have hzero : G.Colorable 0 :=
        SimpleGraph.colorable_zero_iff.mpr hempty
      exact hGnot
        (SimpleGraph.Colorable.mono (Nat.zero_le (k + 1)) hzero)
    let a : Fin (sInf Orders) := Classical.choice hnonempty
    have hN : G.IsIndepSet (G.neighborSet a) :=
      G.isIndepSet_neighborSet_of_triangleFree hGtriangle a
    have hbaseChromatic :
        (baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
      base_chromaticNumber_eq_of_literal_minimum
        G a hk hGtriangle hGnot (by simp only [Orders, Fintype.card_fin])
    have hExtensionTriangle :
        (extension (baseAt G a) (neighborhoodsAt G a)).CliqueFree 3 :=
      SimpleGraph.CliqueFree.comap
        ⟨(decompositionIso G a hN).toCopy⟩ hGtriangle
    obtain ⟨hbaseTriangle, hNeighborhoodIndependent⟩ :=
      (cliqueFree_three_iff
        (baseAt G a) (neighborhoodsAt G a)).mp hExtensionTriangle
    have hNeighborhoodCover :
        Covers (baseAt G a) (neighborhoodsAt G a) (k + 1) :=
      (not_colorable_at_iff G a hN (k + 1)).mp hGnot
    let n : ℕ := Fintype.card (OriginalAt G a)
    let m : ℕ := Fintype.card (CloneAt G a)
    have hbaseCover : HasIndependentCover (baseAt G a) (k + 1) m :=
      independent_cover_of_finite_family
        (baseAt G a) (neighborhoodsAt G a)
        hNeighborhoodIndependent hNeighborhoodCover
    let F : SimpleGraph (Fin n) := (baseAt G a).overFin (n := n) rfl
    let e : baseAt G a ≃g F := (baseAt G a).overFinIso (n := n) rfl
    have hFtriangle : F.CliqueFree 3 :=
      SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩ hbaseTriangle
    have hFchromatic :
        F.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by
      rw [← SimpleGraph.chromaticNumber_congr e]
      simpa only [Nat.cast_add, Nat.cast_one] using hbaseChromatic
    have hFcover : HasIndependentCover F (k + 1) m :=
      independent_cover_map_iso (baseAt G a) F e hbaseCover
    have htau : tau F (k + 1) ≤ m :=
      tau_le_of_independent_cover F hFcover
    have hcost : sInf Costs ≤ n + tau F (k + 1) :=
      Nat.sInf_le ⟨n, F, hFtriangle, hFchromatic, rfl⟩
    have hpartition : sInf Orders = n + m + 1 := by
      simpa only [Fintype.card_fin] using card_decomposition G a
    calc
      1 + sInf Costs ≤ 1 + (n + tau F (k + 1)) :=
        Nat.add_le_add_left hcost 1
      _ ≤ 1 + (n + m) :=
        Nat.add_le_add_left (Nat.add_le_add_left htau n) 1
      _ = sInf Orders := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hpartition.symm

end MathFleetColorCover



/-!
# Every minimum graph has minimum-cover vertex decompositions

For every vertex in a graph attaining the literal finite minimum,
the actual neighborhood clone family has exactly the minimum
independent cover size of the remaining base. The lower bound
comes from replacing that family by an attained minimum cover.
-/

namespace MathFleetColorCover

universe u_m

variable {V : Type u_m}

/--
Every vertex decomposition of a minimum-order triangle-free graph
is cover-optimal. The positive shifted index ensures that the
remaining base has chromatic number at least two.
-/
theorem tau_base_eq_clone_card_of_literal_minimum
    (G : SimpleGraph V)
    (a : V)
    [Fintype V]
    [Fintype (OriginalAt G a)]
    [Fintype (CloneAt G a)]
    {k : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (horder :
      Fintype.card V =
        sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1}) :
    tau (baseAt G a) (k + 1) = Fintype.card (CloneAt G a) := by
  classical
  have hN : G.IsIndepSet (G.neighborSet a) :=
    G.isIndepSet_neighborSet_of_triangleFree htriangle a
  have hbaseChromatic :
      (baseAt G a).chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      base_chromaticNumber_eq_of_literal_minimum
        G a hk htriangle hnot horder
  have hExtensionTriangle :
      (extension (baseAt G a) (neighborhoodsAt G a)).CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap
      ⟨(decompositionIso G a hN).toCopy⟩ htriangle
  obtain ⟨hbaseTriangle, hNeighborhoodIndependent⟩ :=
    (cliqueFree_three_iff
      (baseAt G a) (neighborhoodsAt G a)).mp hExtensionTriangle
  have hNeighborhoodCover :
      Covers (baseAt G a) (neighborhoodsAt G a) (k + 1) :=
    (not_colorable_at_iff G a hN (k + 1)).mp hnot
  have hactualCover :
      HasIndependentCover (baseAt G a) (k + 1)
        (Fintype.card (CloneAt G a)) :=
    independent_cover_of_finite_family
      (baseAt G a) (neighborhoodsAt G a)
      hNeighborhoodIndependent hNeighborhoodCover
  apply Nat.le_antisymm
  · exact tau_le_of_independent_cover (baseAt G a) hactualCover
  · obtain ⟨I, hI, hcover⟩ :=
      independent_cover_at_tau
        (baseAt G a) hbaseTriangle hbaseChromatic
    let E :
        SimpleGraph
          (OriginalAt G a ⊕ Option (Fin (tau (baseAt G a) (k + 1)))) :=
      extension (baseAt G a) I
    have hEtriangle : E.CliqueFree 3 :=
      cliqueFree_three (baseAt G a) I hbaseTriangle hI
    have hbaseColorable : (baseAt G a).Colorable (k + 1) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp
        (le_of_eq hbaseChromatic)
    have hEchromatic :
        E.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1 :=
      (chromaticNumber_eq_succ_iff (baseAt G a) I
        (Nat.succ_pos k) hbaseColorable).mpr hcover
    let N : ℕ :=
      Fintype.card
        (OriginalAt G a ⊕ Option (Fin (tau (baseAt G a) (k + 1))))
    let H : SimpleGraph (Fin N) := E.overFin (n := N) rfl
    let e : E ≃g H := E.overFinIso (n := N) rfl
    have hHtriangle : H.CliqueFree 3 :=
      SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩ hEtriangle
    have hHchromatic :
        H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1 :=
      (SimpleGraph.chromaticNumber_congr e).symm.trans hEchromatic
    have hminimum : Fintype.card V ≤ N := by
      rw [horder]
      exact Nat.sInf_le ⟨H, hHtriangle, hHchromatic⟩
    have hNcard :
        N = Fintype.card (OriginalAt G a) +
          tau (baseAt G a) (k + 1) + 1 := by
      simp only [N, Fintype.card_sum, Fintype.card_option,
        Fintype.card_fin, Nat.add_assoc]
    have hpartition :
        Fintype.card V = Fintype.card (OriginalAt G a) +
          Fintype.card (CloneAt G a) + 1 :=
      card_decomposition G a
    rw [hpartition, hNcard] at hminimum
    exact Nat.le_of_add_le_add_left
      (Nat.le_of_add_le_add_right hminimum)

end MathFleetColorCover



/-!
# Exact pointwise finite-cover budgets

A weighted upper bound for the literal chromatic order minimum
is equivalent to an actual finite independent cover whose whole
extension fits that budget. This equivalence holds pointwise;
it does not assert the eventual existence required by R2.H2.
-/

namespace MathFleetColorCover

/--
The complete finite cover budget is exactly equivalent to a bound
for the next chromatic order minimum. The weight may be zero.
-/
theorem literal_cover_budget_iff
    {k : ℕ}
    (hk : 0 < k)
    (weight budget : ℕ) :
    weight *
        (sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1}) ≤ budget ↔
      ∃ n r : ℕ, ∃ F : SimpleGraph (Fin n),
        F.CliqueFree 3 ∧
          F.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) ∧
            HasIndependentCover F (k + 1) r ∧
              weight * (n + r + 1) ≤ budget := by
  classical
  let Orders : Set ℕ :=
    {n : ℕ |
      ∃ H : SimpleGraph (Fin n),
        H.CliqueFree 3 ∧
          H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1}
  let Costs : Set ℕ :=
    {m : ℕ |
      ∃ n : ℕ, ∃ F : SimpleGraph (Fin n),
        F.CliqueFree 3 ∧
          F.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) ∧
            m = n + tau F (k + 1)}
  have hrecurrence : sInf Orders = 1 + sInf Costs :=
    literal_minimum_cover_recurrence hk
  change weight * sInf Orders ≤ budget ↔ _
  constructor
  · intro hbudget
    have hCosts : Costs.Nonempty := by
      obtain ⟨n, F, htriangle, hchromatic⟩ :=
        triangle_free_exact_witness k
      exact ⟨n + tau F (k + 1), n, F,
        htriangle, hchromatic, rfl⟩
    obtain ⟨n, F, htriangle, hchromatic, hcost⟩ :=
      Nat.sInf_mem hCosts
    have hcover : HasIndependentCover F (k + 1) (tau F (k + 1)) :=
      independent_cover_at_tau F htriangle hchromatic
    have hexact : sInf Orders = n + tau F (k + 1) + 1 := by
      rw [hrecurrence, hcost]
      exact Nat.add_comm _ _
    refine ⟨n, tau F (k + 1), F,
      htriangle, hchromatic, hcover, ?_⟩
    rw [hexact] at hbudget
    exact hbudget
  · rintro ⟨n, r, F, htriangle, hchromatic, hcover, hbudget⟩
    have htau : tau F (k + 1) ≤ r :=
      tau_le_of_independent_cover F hcover
    have hcost : sInf Costs ≤ n + tau F (k + 1) :=
      Nat.sInf_le ⟨n, F, htriangle, hchromatic, rfl⟩
    have horder : sInf Orders ≤ n + r + 1 := by
      calc
        sInf Orders = 1 + sInf Costs := hrecurrence
        _ ≤ 1 + (n + tau F (k + 1)) :=
          Nat.add_le_add_left hcost 1
        _ ≤ 1 + (n + r) :=
          Nat.add_le_add_left (Nat.add_le_add_left htau n) 1
        _ = n + r + 1 := Nat.add_comm _ _
    exact (Nat.mul_le_mul_left weight horder).trans hbudget

end MathFleetColorCover



/-!
# Independent vertex blowups preserve cover cost

A surjective comap replaces each original vertex by a nonempty
independent family of false twins. Its complete set of admissible
independent-cover sizes is unchanged. In particular, this operation
cannot reduce tau while increasing the base order.
-/

namespace MathFleetColorCover

universe u_b v_b

variable {V : Type u_b} {W : Type v_b}

/--
An arbitrary nonempty independent blowup preserves every finite
independent-cover existence statement, at every palette size.
-/
theorem independent_cover_comap_iff_of_surjective
    (G : SimpleGraph V)
    (p : W → V)
    (hp : Function.Surjective p)
    (k m : ℕ) :
    HasIndependentCover (G.comap p) k m ↔
      HasIndependentCover G k m := by
  classical
  constructor
  · rintro ⟨I, hindependent, hcover⟩
    refine ⟨fun j => p '' I j, ?_, ?_⟩
    · intro j x hx y hy hxy hadj
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      exact hindependent j hu hv
        (fun huv => hxy (congrArg p huv)) hadj
    · intro c a
      obtain ⟨j, hj⟩ :=
        hcover (c.comp (SimpleGraph.Hom.comap p G)) a
      refine ⟨j, ?_⟩
      intro b hb
      obtain ⟨x, hx, hcx⟩ := hj b hb
      exact ⟨p x, ⟨x, hx, rfl⟩, hcx⟩
  · rintro ⟨I, hindependent, hcover⟩
    choose s hs using hp
    let e : G →g G.comap p :=
      { toFun := s
        map_rel' := by
          intro x y hadj
          change G.Adj (p (s x)) (p (s y))
          simpa only [hs] using hadj }
    refine ⟨fun j => p ⁻¹' I j, ?_, ?_⟩
    · intro j x hx y hy hxy hadj
      exact hindependent j hx hy (G.ne_of_adj hadj) hadj
    · intro c a
      obtain ⟨j, hj⟩ := hcover (c.comp e) a
      refine ⟨j, ?_⟩
      intro b hb
      obtain ⟨x, hx, hcx⟩ := hj b hb
      refine ⟨s x, ?_, hcx⟩
      change p (s x) ∈ I j
      simpa only [hs] using hx

/--
The cover infimum is invariant under an independent vertex blowup.
The proof compares the complete defining sets, so it requires
neither finiteness nor a separate minimum-attainment hypothesis.
-/
theorem tau_comap_eq_of_surjective
    (G : SimpleGraph V)
    (p : W → V)
    (hp : Function.Surjective p)
    (k : ℕ) :
    tau (G.comap p) k = tau G k := by
  unfold tau
  apply congrArg (fun S : Set ℕ => sInf S)
  exact Set.ext
    (fun m => independent_cover_comap_iff_of_surjective G p hp k m)

end MathFleetColorCover



/-!
# Isolated independent components do not change cover cost

The added vertex type is arbitrary, including empty or infinite types.
For a given apex color, all isolated vertices can receive that color,
so they cannot provide any of the required different colors.
-/

namespace MathFleetColorCover

universe u_i v_i

variable {V : Type u_i}

/-- Disjointly adjoin an arbitrary family of isolated vertices. -/
def isolatedExtension (G : SimpleGraph V) (W : Type v_i) :
    SimpleGraph (V ⊕ W) where
  Adj x y :=
    match x, y with
    | Sum.inl v, Sum.inl w => G.Adj v w
    | _, _ => False
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact G.adj_symm h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    ⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact G.loopless.irrefl x h
    · exact h
    ⟩

/--
Adding an independent isolated component preserves every finite
independent-cover existence statement, for every palette size.
-/
theorem independent_cover_isolated_extension_iff
    (G : SimpleGraph V)
    (W : Type v_i)
    (k m : ℕ) :
    HasIndependentCover (isolatedExtension G W) k m ↔
      HasIndependentCover G k m := by
  constructor
  · rintro ⟨I, hindependent, hcover⟩
    refine ⟨fun j => {x | Sum.inl x ∈ I j}, ?_, ?_⟩
    · intro j x hx y hy hxy hadj
      exact hindependent j hx hy
        (fun h => hxy (Sum.inl.inj h)) hadj
    · intro c a
      let C : (isolatedExtension G W).Coloring (Fin k) :=
        SimpleGraph.Coloring.mk (Sum.elim c (fun _ => a)) (by
          rintro (x | x) (y | y) hadj
          · exact c.valid hadj
          · exact False.elim hadj
          · exact False.elim hadj
          · exact False.elim hadj)
      obtain ⟨j, hj⟩ := hcover C a
      refine ⟨j, ?_⟩
      intro b hb
      obtain ⟨z, hz, hcz⟩ := hj b hb
      rcases z with x | w
      · exact ⟨x, hz, hcz⟩
      · exact False.elim (hb hcz.symm)
  · rintro ⟨I, hindependent, hcover⟩
    refine ⟨fun j => Sum.inl '' I j, ?_, ?_⟩
    · intro j x hx y hy hxy hadj
      rcases hx with ⟨v, hv, rfl⟩
      rcases hy with ⟨w, hw, rfl⟩
      exact hindependent j hv hw
        (fun h => hxy (congrArg Sum.inl h)) hadj
    · intro c a
      let C : G.Coloring (Fin k) :=
        SimpleGraph.Coloring.mk (fun x => c (Sum.inl x)) (by
          intro x y hadj
          exact c.valid hadj)
      obtain ⟨j, hj⟩ := hcover C a
      refine ⟨j, ?_⟩
      intro b hb
      obtain ⟨x, hx, hcx⟩ := hj b hb
      exact ⟨Sum.inl x, ⟨x, hx, rfl⟩, hcx⟩

/--
The cover infimum is unchanged by adjoining isolated vertices.
Equality of the whole size-defining sets makes attainment unnecessary.
-/
theorem tau_isolated_extension
    (G : SimpleGraph V)
    (W : Type v_i)
    (k : ℕ) :
    tau (isolatedExtension G W) k = tau G k := by
  unfold tau
  apply congrArg (fun S : Set ℕ => sInf S)
  exact Set.ext
    (fun m => independent_cover_isolated_extension_iff G W k m)

end MathFleetColorCover



/-!
# Independent-set deletion and exact residual order bounds

One fresh color extends a coloring of the complement of an independent
set. Consequently independent-set deletion preserves a lower chromatic
threshold. A finite residual graph supplies an actual exact-chromatic
witness through the checked successor extraction theorem.
-/

namespace MathFleetColorCover

universe u_dlt

variable {V : Type u_dlt}

/-- One extra color suffices to restore an independent deleted set. -/
theorem colorable_succ_of_independent_complement
    (G : SimpleGraph V)
    (S : Set V)
    {k : ℕ}
    (hS : G.IsIndepSet S)
    (hc : (G.induce Sᶜ).Colorable k) :
    G.Colorable (k + 1) := by
  classical
  rcases hc with ⟨c⟩
  refine ⟨SimpleGraph.Coloring.mk
    (fun x =>
      if hx : x ∈ S then Fin.last k else (c ⟨x, hx⟩).castSucc) ?_⟩
  intro x y hxy
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · exact False.elim (hS hx hy (G.ne_of_adj hxy) hxy)
    · rw [dif_pos hx, dif_neg hy]
      exact (Fin.castSucc_lt_last _).ne'
  · by_cases hy : y ∈ S
    · rw [dif_neg hx, dif_pos hy]
      exact (Fin.castSucc_lt_last _).ne
    · rw [dif_neg hx, dif_neg hy]
      intro heq
      exact c.valid
        (show (G.induce Sᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
        (Fin.castSucc_injective k heq)

/--
Deleting an independent set from a graph that is not (k+1)-colorable
leaves a graph that is not k-colorable, without finiteness assumptions.
-/
theorem not_colorable_independent_complement
    (G : SimpleGraph V)
    (S : Set V)
    (k : ℕ)
    (hS : G.IsIndepSet S)
    (hnot : ¬ G.Colorable (k + 1)) :
    ¬ (G.induce Sᶜ).Colorable k := by
  intro hc
  exact hnot (colorable_succ_of_independent_complement G S hS hc)

/--
The complement of an independent set has order at least the literal
finite triangle-free minimum at chromatic number k+1, provided the
whole graph is not (k+1)-colorable and k>0.

The proof constructs a graph of exactly the required chromatic number;
it does not identify a noncolorability threshold with an exact minimum
without an extraction witness.
-/
theorem literal_minimum_le_card_independent_complement
    (G : SimpleGraph V)
    (S : Set V)
    [Fintype V]
    [Fintype {x : V // x ∉ S}]
    {k : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hS : G.IsIndepSet S)
    (hnot : ¬ G.Colorable (k + 1)) :
    (sInf {n : ℕ |
      ∃ H : SimpleGraph (Fin n),
        H.CliqueFree 3 ∧
          H.chromaticNumber = (k : ℕ∞) + 1}) ≤
      Fintype.card {x : V // x ∉ S} := by
  classical
  let D : SimpleGraph {x : V // x ∉ S} := G.induce Sᶜ
  have hDnot : ¬ D.Colorable k :=
    not_colorable_independent_complement G S k hS hnot
  have hDtriangle : D.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
      SimpleGraph.is3Clique_iff.mp hs
    exact htriangle {x.val, y.val, z.val}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  let n : ℕ := Fintype.card {x : V // x ∉ S}
  let H : SimpleGraph (Fin n) := D.overFin (n := n) rfl
  let e : D ≃g H := D.overFinIso (n := n) rfl
  have hHtriangle : H.CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩ hDtriangle
  have hHnot : ¬ H.Colorable k := by
    intro hc
    exact hDnot ((SimpleGraph.colorable_congr e).mpr hc)
  obtain ⟨K, hKH, hKchromatic⟩ :=
    exists_exact_successor_subgraph H k (Nat.succ_le_of_lt hk) hHnot
  exact Nat.sInf_le ⟨K, hHtriangle.anti hKH, hKchromatic⟩

end MathFleetColorCover



/-!
# Additive independent-cover incidence bounds

The statements concern the actual independent family, not only its
infimum. Independent-set deletion yields a genuine residual graph at
the preceding chromatic threshold. All cardinal inequalities are
additive, so no natural-number subtraction can truncate a deficit.
-/

namespace MathFleetColorCover

universe u_inc v_inc

variable {V : Type u_inc} {J : Type v_inc}

/--
For every independent original set S, the number of clones plus the
base order is at least the literal preceding order minimum plus |S|.
Deleting S together with the apex gives the residual witness.
-/
theorem independent_cover_independent_set_bound
    (G : SimpleGraph V)
    (I : J → Set V)
    (S : Set V)
    [Fintype V]
    [Fintype J]
    {k : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover : Covers G I (k + 1))
    (hS : G.IsIndepSet S) :
    (sInf {n : ℕ |
      ∃ H : SimpleGraph (Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
        Nat.card S ≤ Fintype.card V + Fintype.card J := by
  classical
  let E := extension G I
  let Removed : Set (V ⊕ Option J) := fun z =>
    match z with
    | Sum.inl x => x ∈ S
    | Sum.inr none => True
    | Sum.inr (some _) => False
  have hRemoved : E.IsIndepSet Removed := by
    rintro (x | (_ | i)) hx (y | (_ | j)) hy hxy hadj
    · exact hS hx hy (G.ne_of_adj hadj) hadj
    · exact hadj
    · exact hy
    · exact hadj
    · exact hadj
    · exact hy
    · exact hx
    · exact hx
    · exact hx
  let e :
      {z : V ⊕ Option J // z ∉ Removed} ≃
        ({x : V // x ∉ S} ⊕ J) :=
    { toFun := by
        rintro ⟨(x | (_ | j)), hz⟩
        · exact Sum.inl ⟨x, hz⟩
        · exact False.elim (hz True.intro)
        · exact Sum.inr j
      invFun := by
        rintro (x | j)
        · exact ⟨Sum.inl x.val, x.property⟩
        · exact ⟨Sum.inr (some j), fun h => h⟩
      left_inv := by
        rintro ⟨(x | (_ | j)), hz⟩
        · rfl
        · exact False.elim (hz True.intro)
        · rfl
      right_inv := by
        rintro (x | j) <;> rfl }
  have hEtriangle : E.CliqueFree 3 :=
    cliqueFree_three G I htriangle hI
  have hEnot : ¬ E.Colorable (k + 1) :=
    (not_colorable_iff G I (k + 1)).mpr hcover
  have hbound :=
    literal_minimum_le_card_independent_complement
      E Removed hk hEtriangle hRemoved hEnot
  have hresidual :
      Fintype.card {z : V ⊕ Option J // z ∉ Removed} =
        Fintype.card {x : V // x ∉ S} + Fintype.card J := by
    simpa only [Fintype.card_sum] using Fintype.card_congr e
  rw [hresidual] at hbound
  have hpartition :
      Fintype.card S + Fintype.card {x : V // x ∉ S} =
        Fintype.card V := by
    simpa only [Fintype.card_sum] using
      Fintype.card_congr (Equiv.sumCompl (fun x : V => x ∈ S))
  have htotal :
      (sInf {n : ℕ |
        ∃ H : SimpleGraph (Fin n),
          H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
          Fintype.card S ≤ Fintype.card V + Fintype.card J := by
    calc
      _ ≤ (Fintype.card {x : V // x ∉ S} +
          Fintype.card J) + Fintype.card S :=
        Nat.add_le_add_right hbound _
      _ = (Fintype.card S + Fintype.card {x : V // x ∉ S}) +
          Fintype.card J := by
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = Fintype.card V + Fintype.card J := by rw [hpartition]
  simpa only [Nat.card_eq_fintype_card] using htotal

/--
For every independent original set S, count only clones whose
neighborhood intersects S. Deleting S and all other clones gives
the sharp additive incidence restriction.
-/
theorem independent_cover_incidence_bound
    (G : SimpleGraph V)
    (I : J → Set V)
    (S : Set V)
    [Fintype V]
    [Fintype J]
    {k : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover : Covers G I (k + 1))
    (hS : G.IsIndepSet S) :
    (sInf {n : ℕ |
      ∃ H : SimpleGraph (Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
        Nat.card S ≤
      Fintype.card V + Nat.card {j : J // (I j ∩ S).Nonempty} + 1 := by
  classical
  let E := extension G I
  let Hit : J → Prop := fun j => (I j ∩ S).Nonempty
  let Removed : Set (V ⊕ Option J) := fun z =>
    match z with
    | Sum.inl x => x ∈ S
    | Sum.inr none => False
    | Sum.inr (some j) => ¬ Hit j
  have hRemoved : E.IsIndepSet Removed := by
    rintro (x | (_ | i)) hx (y | (_ | j)) hy hxy hadj
    · exact hS hx hy (G.ne_of_adj hadj) hadj
    · exact hy
    · exact hy ⟨x, hadj, hx⟩
    · exact hx
    · exact hx
    · exact hx
    · exact hx ⟨y, hadj, hy⟩
    · exact hy
    · exact hadj
  let e :
      {z : V ⊕ Option J // z ∉ Removed} ≃
        ({x : V // x ∉ S} ⊕ Option {j : J // Hit j}) :=
    { toFun := by
        rintro ⟨(x | (_ | j)), hz⟩
        · exact Sum.inl ⟨x, hz⟩
        · exact Sum.inr none
        · exact Sum.inr (some ⟨j, Classical.byContradiction hz⟩)
      invFun := by
        rintro (x | (_ | j))
        · exact ⟨Sum.inl x.val, x.property⟩
        · exact ⟨Sum.inr none, fun h => h⟩
        · exact ⟨Sum.inr (some j.val), fun h => h j.property⟩
      left_inv := by
        rintro ⟨(x | (_ | j)), hz⟩ <;> rfl
      right_inv := by
        rintro (x | (_ | j)) <;> rfl }
  have hEtriangle : E.CliqueFree 3 :=
    cliqueFree_three G I htriangle hI
  have hEnot : ¬ E.Colorable (k + 1) :=
    (not_colorable_iff G I (k + 1)).mpr hcover
  have hbound :=
    literal_minimum_le_card_independent_complement
      E Removed hk hEtriangle hRemoved hEnot
  have hresidual :
      Fintype.card {z : V ⊕ Option J // z ∉ Removed} =
        Fintype.card {x : V // x ∉ S} +
          Fintype.card {j : J // Hit j} + 1 := by
    simpa only [Fintype.card_sum, Fintype.card_option, Nat.add_assoc] using
      Fintype.card_congr e
  rw [hresidual] at hbound
  have hpartition :
      Fintype.card S + Fintype.card {x : V // x ∉ S} =
        Fintype.card V := by
    simpa only [Fintype.card_sum] using
      Fintype.card_congr (Equiv.sumCompl (fun x : V => x ∈ S))
  have htotal :
      (sInf {n : ℕ |
        ∃ H : SimpleGraph (Fin n),
          H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
          Fintype.card S ≤
        Fintype.card V + Fintype.card {j : J // Hit j} + 1 := by
    calc
      _ ≤ (Fintype.card {x : V // x ∉ S} +
          Fintype.card {j : J // Hit j} + 1) + Fintype.card S :=
        Nat.add_le_add_right hbound _
      _ = (Fintype.card S + Fintype.card {x : V // x ∉ S}) +
          Fintype.card {j : J // Hit j} + 1 := by
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = Fintype.card V + Fintype.card {j : J // Hit j} + 1 := by
        rw [hpartition]
  simpa only [Nat.card_eq_fintype_card, Hit] using htotal

end MathFleetColorCover



/-!
# Cover-excess consequences in additive natural-number form

When the base order is the literal preceding minimum plus t,
the actual-family incidence inequalities give lower bounds on
cover size and on every independent set's incident clone count.
-/

namespace MathFleetColorCover

universe u_exc v_exc

variable {V : Type u_exc} {J : Type v_exc}

/-- Every independent original set has size at most excess plus cover size. -/
theorem independent_cover_excess_bound
    (G : SimpleGraph V)
    (I : J → Set V)
    (S : Set V)
    [Fintype V]
    [Fintype J]
    {k t : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover : Covers G I (k + 1))
    (hS : G.IsIndepSet S)
    (horder :
      Fintype.card V =
        (sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    Nat.card S ≤ t + Fintype.card J := by
  have h :=
    independent_cover_independent_set_bound G I S hk htriangle hI hcover hS
  rw [horder] at h
  exact Nat.le_of_add_le_add_left
    (by simpa only [Nat.add_assoc] using h)

/--
Every independent original set has size at most excess plus one
plus the number of clone neighborhoods meeting it.
-/
theorem independent_cover_incidence_excess_bound
    (G : SimpleGraph V)
    (I : J → Set V)
    (S : Set V)
    [Fintype V]
    [Fintype J]
    {k t : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover : Covers G I (k + 1))
    (hS : G.IsIndepSet S)
    (horder :
      Fintype.card V =
        (sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    Nat.card S ≤
      t + Nat.card {j : J // (I j ∩ S).Nonempty} + 1 := by
  have h :=
    independent_cover_incidence_bound G I S hk htriangle hI hcover hS
  rw [horder] at h
  exact Nat.le_of_add_le_add_left
    (by simpa only [Nat.add_assoc] using h)

end MathFleetColorCover



/-!
# Closed-neighborhood order and pointwise cover incidence

A closed-neighborhood complement still exceeds the preceding
colorability threshold. This removes the extra apex allowance and
gives the sharper original-vertex and clone-neighborhood bounds.
-/

namespace MathFleetColorCover

universe u_deg v_deg

variable {V : Type u_deg} {J : Type v_deg}

/--
Every vertex of a finite triangle-free graph that is not
(k+1)-colorable leaves at least the literal (k+1)-chromatic minimum
outside its closed neighborhood.
-/
theorem literal_minimum_add_neighbor_card_le
    (G : SimpleGraph V)
    (a : V)
    [Fintype V]
    {k : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1)) :
    (sInf {n : ℕ |
      ∃ H : SimpleGraph (Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
      Nat.card (G.neighborSet a) + 1 ≤ Fintype.card V := by
  classical
  have hN : G.IsIndepSet (G.neighborSet a) :=
    G.isIndepSet_neighborSet_of_triangleFree htriangle a
  have hExtensionTriangle :
      (extension (baseAt G a) (neighborhoodsAt G a)).CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap
      ⟨(decompositionIso G a hN).toCopy⟩ htriangle
  have hbaseTriangle : (baseAt G a).CliqueFree 3 :=
    ((cliqueFree_three_iff
      (baseAt G a) (neighborhoodsAt G a)).mp hExtensionTriangle).1
  have hbaseNot : ¬ (baseAt G a).Colorable k := by
    intro hc
    exact hnot
      ((SimpleGraph.colorable_congr (decompositionIso G a hN)).mp
        (colorable_succ (baseAt G a) (neighborhoodsAt G a) hk hc))
  let n : ℕ := Fintype.card (OriginalAt G a)
  let H : SimpleGraph (Fin n) := (baseAt G a).overFin (n := n) rfl
  let e : baseAt G a ≃g H := (baseAt G a).overFinIso (n := n) rfl
  have hHtriangle : H.CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩ hbaseTriangle
  have hHnot : ¬ H.Colorable k := by
    intro hc
    exact hbaseNot ((SimpleGraph.colorable_congr e).mpr hc)
  obtain ⟨K, hKH, hKchromatic⟩ :=
    exists_exact_successor_subgraph H k (Nat.succ_le_of_lt hk) hHnot
  have hbound :
      (sInf {m : ℕ |
        ∃ F : SimpleGraph (Fin m),
          F.CliqueFree 3 ∧ F.chromaticNumber = (k : ℕ∞) + 1}) ≤ n :=
    Nat.sInf_le ⟨K, hHtriangle.anti hKH, hKchromatic⟩
  have htotal :
      (sInf {m : ℕ |
        ∃ F : SimpleGraph (Fin m),
          F.CliqueFree 3 ∧ F.chromaticNumber = (k : ℕ∞) + 1}) +
        Fintype.card (CloneAt G a) + 1 ≤ Fintype.card V := by
    calc
      _ ≤ n + Fintype.card (CloneAt G a) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right hbound _) 1
      _ = Fintype.card V := (card_decomposition G a).symm
  let eN : CloneAt G a ≃ G.neighborSet a :=
    { toFun := fun z => ⟨z.val, z.property⟩
      invFun := fun z => ⟨z.val, z.property⟩
      left_inv := by rintro ⟨z, hz⟩; rfl
      right_inv := by rintro ⟨z, hz⟩; rfl }
  have hcard :
      Fintype.card (CloneAt G a) = Nat.card (G.neighborSet a) :=
    (Fintype.card_congr eN).trans
      (Nat.card_eq_fintype_card (α := G.neighborSet a)).symm
  rw [← hcard]
  exact htotal

/--
At an original vertex x, its old degree plus the number of cover
sets containing x is bounded by base order plus clone count minus
the preceding literal minimum, stated without subtraction.
-/
theorem independent_cover_original_incidence_bound
    (G : SimpleGraph V)
    (I : J → Set V)
    (x : V)
    [Fintype V]
    [Fintype J]
    {k : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover : Covers G I (k + 1)) :
    (sInf {n : ℕ |
      ∃ H : SimpleGraph (Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
      Nat.card (G.neighborSet x) + Nat.card {j : J // x ∈ I j} ≤
        Fintype.card V + Fintype.card J := by
  classical
  let E := extension G I
  let e :
      CloneAt E (Sum.inl x) ≃
        ((G.neighborSet x) ⊕ {j : J // x ∈ I j}) :=
    { toFun := by
        rintro ⟨(y | (_ | j)), hy⟩
        · exact Sum.inl ⟨y, hy⟩
        · exact False.elim hy
        · exact Sum.inr ⟨j, hy⟩
      invFun := by
        rintro (y | j)
        · exact ⟨Sum.inl y.val, y.property⟩
        · exact ⟨Sum.inr (some j.val), j.property⟩
      left_inv := by
        rintro ⟨(y | (_ | j)), hy⟩
        · rfl
        · exact False.elim hy
        · rfl
      right_inv := by
        rintro (y | j) <;> rfl }
  have hEtriangle : E.CliqueFree 3 :=
    cliqueFree_three G I htriangle hI
  have hEnot : ¬ E.Colorable (k + 1) :=
    (not_colorable_iff G I (k + 1)).mpr hcover
  let eN : CloneAt E (Sum.inl x) ≃ E.neighborSet (Sum.inl x) :=
    { toFun := fun z => ⟨z.val, z.property⟩
      invFun := fun z => ⟨z.val, z.property⟩
      left_inv := by rintro ⟨z, hz⟩; rfl
      right_inv := by rintro ⟨z, hz⟩; rfl }
  have hcard :
      Fintype.card (CloneAt E (Sum.inl x)) =
        Nat.card (E.neighborSet (Sum.inl x)) :=
    (Fintype.card_congr eN).trans
      (Nat.card_eq_fintype_card (α := E.neighborSet (Sum.inl x))).symm
  have hbound :
      (sInf {n : ℕ |
        ∃ H : SimpleGraph (Fin n),
          H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
        Fintype.card (CloneAt E (Sum.inl x)) + 1 ≤
          Fintype.card (V ⊕ Option J) := by
    have h := literal_minimum_add_neighbor_card_le
      E (Sum.inl x) hk hEtriangle hEnot
    rw [← hcard] at h
    exact h
  have hdegree :
      Fintype.card (CloneAt E (Sum.inl x)) =
        Fintype.card (G.neighborSet x) +
          Fintype.card {j : J // x ∈ I j} := by
    simpa only [Fintype.card_sum] using Fintype.card_congr e
  have horder :
      Fintype.card (V ⊕ Option J) =
        Fintype.card V + Fintype.card J + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Nat.add_assoc]
  rw [hdegree, horder] at hbound
  have hcancel := Nat.le_of_add_le_add_right hbound
  simpa only [Nat.card_eq_fintype_card, Nat.add_assoc] using hcancel

/--
Every actual clone neighborhood has size plus one bounded by the
same total overhead. The additional one is the clone's apex edge.
-/
theorem independent_cover_neighborhood_size_bound
    (G : SimpleGraph V)
    (I : J → Set V)
    (j : J)
    [Fintype V]
    [Fintype J]
    {k : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ i : J, G.IsIndepSet (I i))
    (hcover : Covers G I (k + 1)) :
    (sInf {n : ℕ |
      ∃ H : SimpleGraph (Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
      Nat.card (I j) + 1 ≤ Fintype.card V + Fintype.card J := by
  classical
  let E := extension G I
  let e : CloneAt E (Sum.inr (some j)) ≃ Option (I j) :=
    { toFun := by
        rintro ⟨(x | (_ | i)), hx⟩
        · exact some ⟨x, hx⟩
        · exact none
        · exact False.elim hx
      invFun := by
        rintro (_ | x)
        · exact ⟨Sum.inr none, True.intro⟩
        · exact ⟨Sum.inl x.val, x.property⟩
      left_inv := by
        rintro ⟨(x | (_ | i)), hx⟩
        · rfl
        · rfl
        · exact False.elim hx
      right_inv := by
        rintro (_ | x) <;> rfl }
  have hEtriangle : E.CliqueFree 3 :=
    cliqueFree_three G I htriangle hI
  have hEnot : ¬ E.Colorable (k + 1) :=
    (not_colorable_iff G I (k + 1)).mpr hcover
  let eN :
      CloneAt E (Sum.inr (some j)) ≃ E.neighborSet (Sum.inr (some j)) :=
    { toFun := fun z => ⟨z.val, z.property⟩
      invFun := fun z => ⟨z.val, z.property⟩
      left_inv := by rintro ⟨z, hz⟩; rfl
      right_inv := by rintro ⟨z, hz⟩; rfl }
  have hcard :
      Fintype.card (CloneAt E (Sum.inr (some j))) =
        Nat.card (E.neighborSet (Sum.inr (some j))) :=
    (Fintype.card_congr eN).trans
      (Nat.card_eq_fintype_card
        (α := E.neighborSet (Sum.inr (some j)))).symm
  have hbound :
      (sInf {n : ℕ |
        ∃ H : SimpleGraph (Fin n),
          H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
        Fintype.card (CloneAt E (Sum.inr (some j))) + 1 ≤
          Fintype.card (V ⊕ Option J) := by
    have h := literal_minimum_add_neighbor_card_le
      E (Sum.inr (some j)) hk hEtriangle hEnot
    rw [← hcard] at h
    exact h
  have hdegree :
      Fintype.card (CloneAt E (Sum.inr (some j))) =
        Fintype.card (I j) + 1 := by
    simpa only [Fintype.card_option] using Fintype.card_congr e
  have horder :
      Fintype.card (V ⊕ Option J) =
        Fintype.card V + Fintype.card J + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Nat.add_assoc]
  rw [hdegree, horder] at hbound
  have hcancel := Nat.le_of_add_le_add_right hbound
  simpa only [Nat.card_eq_fintype_card, Nat.add_assoc] using hcancel

end MathFleetColorCover



/-!
# Pointwise cover-degree bounds at fixed excess

Substitution of the exact base order into the sharp vertex bounds
gives the remaining local restrictions from the cover-excess argument.
-/

namespace MathFleetColorCover

universe u_dex v_dex

variable {V : Type u_dex} {J : Type v_dex}

/-- Old degree plus cover incidence is at most excess plus clone count. -/
theorem independent_cover_original_incidence_excess_bound
    (G : SimpleGraph V)
    (I : J → Set V)
    (x : V)
    [Fintype V]
    [Fintype J]
    {k t : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover : Covers G I (k + 1))
    (horder :
      Fintype.card V =
        (sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    Nat.card (G.neighborSet x) + Nat.card {j : J // x ∈ I j} ≤
      t + Fintype.card J := by
  have h :=
    independent_cover_original_incidence_bound G I x hk htriangle hI hcover
  rw [horder] at h
  exact Nat.le_of_add_le_add_left
    (by simpa only [Nat.add_assoc] using h)

/-- Each clone neighborhood has size plus one at most excess plus clone count. -/
theorem independent_cover_neighborhood_excess_bound
    (G : SimpleGraph V)
    (I : J → Set V)
    (j : J)
    [Fintype V]
    [Fintype J]
    {k t : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ i : J, G.IsIndepSet (I i))
    (hcover : Covers G I (k + 1))
    (horder :
      Fintype.card V =
        (sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    Nat.card (I j) + 1 ≤ t + Fintype.card J := by
  have h :=
    independent_cover_neighborhood_size_bound G I j hk htriangle hI hcover
  rw [horder] at h
  exact Nat.le_of_add_le_add_left
    (by simpa only [Nat.add_assoc] using h)

end MathFleetColorCover



/-!
# Every member of a minimum cover has a private requirement

Deleting a member which is never uniquely needed would produce a
smaller independent cover. A private requirement forces the member
to contain representatives of every color except its chosen apex color.
-/

namespace MathFleetColorCover

universe u_priv

variable {V : Type u_priv}

/--
Each member of an attained minimum independent cover is the unique
member meeting some proper-coloring/apex requirement.
-/
theorem minimum_cover_private_requirement
    (G : SimpleGraph V)
    (k : ℕ)
    (I : Fin (tau G k) → Set V)
    (hI : ∀ i : Fin (tau G k), G.IsIndepSet (I i))
    (hcover : Covers G I k)
    (j : Fin (tau G k)) :
    ∃ c : G.Coloring (Fin k), ∃ a : Fin k,
      ∀ i : Fin (tau G k),
        (∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ I i ∧ c x = b) ↔ i = j := by
  classical
  by_contra hprivate
  have hwithout :
      Covers G (fun i : {i : Fin (tau G k) // i ≠ j} => I i.val) k := by
    intro c a
    have hexists :
        ∃ i : Fin (tau G k), i ≠ j ∧
          ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I i ∧ c x = b := by
      by_contra hnone
      obtain ⟨i, hi⟩ := hcover c a
      have hij : i = j := by
        by_contra hne
        exact hnone ⟨i, hne, hi⟩
      apply hprivate
      refine ⟨c, a, ?_⟩
      intro l
      constructor
      · intro hl
        by_contra hlj
        exact hnone ⟨l, hlj, hl⟩
      · intro hlj
        subst l
        simpa only [hij] using hi
    obtain ⟨i, hij, hi⟩ := hexists
    exact ⟨⟨i, hij⟩, hi⟩
  have hsmaller :
      HasIndependentCover G k
        (Fintype.card {i : Fin (tau G k) // i ≠ j}) :=
    independent_cover_of_finite_family G
      (fun i : {i : Fin (tau G k) // i ≠ j} => I i.val)
      (fun i => hI i.val) hwithout
  have hle := tau_le_of_independent_cover G hsmaller
  have hlt :
      Fintype.card {i : Fin (tau G k) // i ≠ j} < tau G k := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_subtype_lt
        (p := fun i : Fin (tau G k) => i ≠ j)
        (x := j) (fun h => h rfl))
  exact (not_lt_of_ge hle) hlt

/--
A finite set containing all palette colors except possibly a has
size at least palette size minus one, stated additively.
-/
theorem palette_le_card_add_one_of_hits_except
    (G : SimpleGraph V)
    (S : Set V)
    [Fintype V]
    {k : ℕ}
    (c : G.Coloring (Fin k))
    (a : Fin k)
    (hhit : ∀ b : Fin k, b ≠ a →
      ∃ x : V, x ∈ S ∧ c x = b) :
    k ≤ Nat.card S + 1 := by
  classical
  let f : Option S → Fin k
    | none => a
    | some x => c x.val
  have hf : Function.Surjective f := by
    intro b
    by_cases hb : b = a
    · exact ⟨none, hb.symm⟩
    · obtain ⟨x, hx, hcx⟩ := hhit b hb
      exact ⟨some ⟨x, hx⟩, hcx⟩
  have hcard := Fintype.card_le_of_surjective f hf
  simpa only [Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_option] using hcard

/--
At palette k+1, each actual member of a minimum independent cover
has at least k vertices. No triangle-free or exact-chromatic
hypothesis is needed once such an attained family is supplied.
-/
theorem minimum_cover_neighborhood_size
    (G : SimpleGraph V)
    [Fintype V]
    (k : ℕ)
    (I : Fin (tau G (k + 1)) → Set V)
    (hI : ∀ i : Fin (tau G (k + 1)), G.IsIndepSet (I i))
    (hcover : Covers G I (k + 1))
    (j : Fin (tau G (k + 1))) :
    k ≤ Nat.card (I j) := by
  obtain ⟨c, a, hprivate⟩ :=
    minimum_cover_private_requirement G (k + 1) I hI hcover j
  have hsize :=
    palette_le_card_add_one_of_hits_except G (I j) c a
      ((hprivate j).mpr rfl)
  exact Nat.le_of_add_le_add_right hsize

end MathFleetColorCover



/-!
# Summing the actual cover-incidence restrictions

An explicit incidence equivalence swaps the original and clone
coordinates. This turns the pointwise bounds into a global constraint,
then minimum-cover irredundancy supplies the palette-size contribution.
-/

namespace MathFleetColorCover

open scoped BigOperators

universe u_sum v_sum

variable {V : Type u_sum} {J : Type v_sum}

/-- Count original-clone memberships in either order. -/
theorem sum_cover_incidence_eq_sum_neighborhood_card
    (I : J → Set V)
    [Fintype V]
    [Fintype J] :
    (∑ x : V, Nat.card {j : J // x ∈ I j}) =
      ∑ j : J, Nat.card (I j) := by
  let e :
      (Σ x : V, {j : J // x ∈ I j}) ≃
        (Σ j : J, I j) :=
    { toFun := fun z => ⟨z.2.val, ⟨z.1, z.2.property⟩⟩
      invFun := fun z => ⟨z.2.val, ⟨z.1, z.2.property⟩⟩
      left_inv := by rintro ⟨x, j, h⟩; rfl
      right_inv := by rintro ⟨j, x, h⟩; rfl }
  simpa only [Nat.card_sigma] using Nat.card_congr e

/--
The summed old degrees and all neighborhood sizes are bounded by
base order times total excess plus clone count.
-/
theorem independent_cover_total_incidence_excess_bound
    (G : SimpleGraph V)
    (I : J → Set V)
    [Fintype V]
    [Fintype J]
    {k t : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover : Covers G I (k + 1))
    (horder :
      Fintype.card V =
        (sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    (∑ x : V, Nat.card (G.neighborSet x)) +
      (∑ j : J, Nat.card (I j)) ≤
        Fintype.card V * (t + Fintype.card J) := by
  classical
  have hsum :
      (∑ x : V,
        (Nat.card (G.neighborSet x) + Nat.card {j : J // x ∈ I j})) ≤
          ∑ _x : V, (t + Fintype.card J) := by
    apply Finset.sum_le_sum
    intro x hx
    exact independent_cover_original_incidence_excess_bound
      G I x hk htriangle hI hcover horder
  rw [Finset.sum_add_distrib,
    sum_cover_incidence_eq_sum_neighborhood_card I] at hsum
  simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] using hsum

/--
For an attained minimum cover at palette k+1, every neighborhood
contributes at least k incidences to the summed bound.
-/
theorem minimum_cover_total_degree_excess_bound
    (G : SimpleGraph V)
    [Fintype V]
    {k t : ℕ}
    (I : Fin (tau G (k + 1)) → Set V)
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : Fin (tau G (k + 1)), G.IsIndepSet (I j))
    (hcover : Covers G I (k + 1))
    (horder :
      Fintype.card V =
        (sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    (∑ x : V, Nat.card (G.neighborSet x)) +
      tau G (k + 1) * k ≤
        Fintype.card V * (t + tau G (k + 1)) := by
  classical
  have hsize :
      tau G (k + 1) * k ≤
        ∑ j : Fin (tau G (k + 1)), Nat.card (I j) := by
    have hsum :
        (∑ _j : Fin (tau G (k + 1)), k) ≤
          ∑ j : Fin (tau G (k + 1)), Nat.card (I j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact minimum_cover_neighborhood_size G k I hI hcover j
    simpa only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul] using hsum
  calc
    _ ≤ (∑ x : V, Nat.card (G.neighborSet x)) +
        (∑ j : Fin (tau G (k + 1)), Nat.card (I j)) :=
      Nat.add_le_add_left hsize _
    _ ≤ Fintype.card V * (t + tau G (k + 1)) := by
      simpa only [Fintype.card_fin] using
        independent_cover_total_incidence_excess_bound
          G I hk htriangle hI hcover horder

end MathFleetColorCover



/-!
# The minimum-cover edge-density obstruction

Additional header import required for this appendix:
  import Mathlib.Combinatorics.SimpleGraph.DegreeSum

The graph degree-sum identity converts the summed incidence result
into an edge-count inequality. This additive formulation is equivalent
to the cover-excess density restriction and uses no truncated subtraction.
-/

namespace MathFleetColorCover

open scoped BigOperators

universe u_edge

variable {V : Type u_edge}

/--
At palette k+1 and exact base excess t, the attained minimum cover
satisfies 2|E| + tau*k <= |V|*(t+tau).
-/
theorem tau_edge_density_excess_bound
    (G : SimpleGraph V)
    [Fintype V]
    {k t : ℕ}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞) + 1)
    (horder :
      Fintype.card V =
        (sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    2 * Nat.card G.edgeSet + tau G (k + 1) * k ≤
      Fintype.card V * (t + tau G (k + 1)) := by
  classical
  have hchromatic' :
      G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hchromatic
  obtain ⟨I, hI, hcover⟩ :=
    independent_cover_at_tau G htriangle hchromatic'
  have hbound :=
    minimum_cover_total_degree_excess_bound
      G I hk htriangle hI hcover horder
  have hdegree :
      (∑ x : V, Nat.card (G.neighborSet x)) =
        2 * Nat.card G.edgeSet := by
    simpa only [Nat.card_eq_fintype_card,
      SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_edgeSet] using
      G.sum_degrees_eq_twice_card_edges
  rw [hdegree] at hbound
  exact hbound

end MathFleetColorCover



/-!
# Lower bounds from exclusive color-cover requirements

A supplied container family contains every independent vertex set.
If no container can meet two distinct proper-coloring/apex requirements,
then every actual independent cover needs at least one member per
requirement. The container sets need not themselves be assumed
independent: containment and exclusivity are exactly what the proof uses.

The palette may be empty. Explicit apex colors then force the finite
requirement type to be empty, so no positive-palette assumption is needed.
-/

namespace MathFleetColorCover

universe u_certificate v_certificate w_certificate z_certificate

variable {V : Type u_certificate} {J : Type v_certificate}
variable {K : Type w_certificate} {L : Type z_certificate}

/--
Exclusive requirements over a complete container family give a lower
bound on the size of every actual independent color cover.
-/
theorem card_le_cover_of_exclusive_requirements
    (G : SimpleGraph V)
    (I : J → Set V)
    (M : L → Set V)
    [Fintype J]
    [Fintype K]
    (q : ℕ)
    (c : K → G.Coloring (Fin q))
    (a : K → Fin q)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (Fin q), ∀ apex : Fin q,
        ∃ j : J, ∀ b : Fin q, b ≠ apex →
          ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hexclusive :
      ∀ l : L, ∀ p r : K,
        (∀ b : Fin q, b ≠ a p → ∃ x : V, x ∈ M l ∧ c p x = b) →
        (∀ b : Fin q, b ≠ a r → ∃ x : V, x ∈ M l ∧ c r x = b) →
        p = r) :
    Fintype.card K ≤ Fintype.card J := by
  classical
  let pick : K → J :=
    fun p => Classical.choose (hcover (c p) (a p))
  have hpick (p : K) :
      ∀ b : Fin q, b ≠ a p →
        ∃ x : V, x ∈ I (pick p) ∧ c p x = b :=
    Classical.choose_spec (hcover (c p) (a p))
  have hinjective : Function.Injective pick := by
    intro p r hpr
    obtain ⟨l, hcontains⟩ :=
      hcomplete (I (pick p)) (hI (pick p))
    apply hexclusive l p r
    · intro b hb
      obtain ⟨x, hx, hcx⟩ := hpick p b hb
      exact ⟨x, hcontains hx, hcx⟩
    · intro b hb
      obtain ⟨x, hx, hcx⟩ := hpick r b hb
      have hx' : x ∈ I (pick p) := by
        rw [hpr]
        exact hx
      exact ⟨x, hcontains hx', hcx⟩
  exact Fintype.card_le_of_injective pick hinjective

/--
Apply the same finite lower certificate to an explicitly attained
minimum cover. This does not assume the requested lower bound or
claim that any particular finite certificate data have been checked.
-/
theorem card_le_tau_of_exclusive_requirements
    (G : SimpleGraph V)
    (q : ℕ)
    (I : Fin (tau G q) → Set V)
    (M : L → Set V)
    [Fintype K]
    (c : K → G.Coloring (Fin q))
    (a : K → Fin q)
    (hI : ∀ j : Fin (tau G q), G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (Fin q), ∀ apex : Fin q,
        ∃ j : Fin (tau G q), ∀ b : Fin q, b ≠ apex →
          ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hexclusive :
      ∀ l : L, ∀ p r : K,
        (∀ b : Fin q, b ≠ a p → ∃ x : V, x ∈ M l ∧ c p x = b) →
        (∀ b : Fin q, b ≠ a r → ∃ x : V, x ∈ M l ∧ c r x = b) →
        p = r) :
    Fintype.card K ≤ tau G q := by
  have hbound :=
    card_le_cover_of_exclusive_requirements
      G I M q c a hI hcover hcomplete hexclusive
  simpa only [Fintype.card_fin] using hbound

end MathFleetColorCover



/-!
# Weighted lower certificates for independent color covers

The finite support A(l) contains every requirement met by container M(l).
Each container's total support weight is bounded by a common capacity.
Choose an actual cover member for every requirement; its assigned
requirements lie in one container support. Summing the disjoint fibers
gives the exact weighted lower bound.

Supports may overapproximate eligibility. Weights and capacity are natural
numbers, including zero; no division, positivity, finite vertex set, or
finite container index is needed.
-/

namespace MathFleetColorCover

open scoped BigOperators

universe u_weight v_weight w_weight z_weight

variable {V : Type u_weight} {J : Type v_weight}
variable {K : Type w_weight} {L : Type z_weight}

/-- Exact integer-capacity lower bound for every actual independent cover. -/
theorem weight_sum_le_cover_mul_capacity
    (G : SimpleGraph V)
    (I : J → Set V)
    (M : L → Set V)
    (A : L → Finset K)
    [Fintype J]
    [Fintype K]
    (weight : K → ℕ)
    (capacity q : ℕ)
    (c : K → G.Coloring (Fin q))
    (a : K → Fin q)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (Fin q), ∀ apex : Fin q,
        ∃ j : J, ∀ b : Fin q, b ≠ apex →
          ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hsupport :
      ∀ l : L, ∀ p : K,
        (∀ b : Fin q, b ≠ a p → ∃ x : V, x ∈ M l ∧ c p x = b) →
        p ∈ A l)
    (hcapacity : ∀ l : L, (∑ p ∈ A l, weight p) ≤ capacity) :
    (∑ p : K, weight p) ≤ Fintype.card J * capacity := by
  classical
  let pick : K → J :=
    fun p => Classical.choose (hcover (c p) (a p))
  have hpick (p : K) :
      ∀ b : Fin q, b ≠ a p →
        ∃ x : V, x ∈ I (pick p) ∧ c p x = b :=
    Classical.choose_spec (hcover (c p) (a p))
  have hfiber (j : J) :
      (∑ p ∈ Finset.univ.filter (fun p : K => pick p = j), weight p) ≤
        capacity := by
    obtain ⟨l, hcontains⟩ := hcomplete (I j) (hI j)
    have hsubset :
        Finset.univ.filter (fun p : K => pick p = j) ⊆ A l := by
      intro p hp
      have hpj : pick p = j := (Finset.mem_filter.mp hp).2
      apply hsupport l p
      intro b hb
      obtain ⟨x, hx, hcx⟩ := hpick p b hb
      have hx' : x ∈ I j := by
        simpa only [hpj] using hx
      exact ⟨x, hcontains hx', hcx⟩
    calc
      _ ≤ ∑ p ∈ A l, weight p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun _ _ _ => Nat.zero_le _)
      _ ≤ capacity := hcapacity l
  have htotal :
      (∑ j : J,
        ∑ p ∈ Finset.univ.filter (fun p : K => pick p = j), weight p) =
        ∑ p : K, weight p :=
    Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset K))
      (t := (Finset.univ : Finset J))
      (g := pick) (fun p _ => Finset.mem_univ (pick p)) weight
  calc
    _ = ∑ j : J,
        ∑ p ∈ Finset.univ.filter (fun p : K => pick p = j), weight p :=
      htotal.symm
    _ ≤ ∑ _j : J, capacity := by
      apply Finset.sum_le_sum
      intro j hj
      exact hfiber j
    _ = Fintype.card J * capacity := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

/-- Apply the exact weighted certificate to an explicitly attained minimum cover. -/
theorem weight_sum_le_tau_mul_capacity
    (G : SimpleGraph V)
    (q : ℕ)
    (I : Fin (tau G q) → Set V)
    (M : L → Set V)
    (A : L → Finset K)
    [Fintype K]
    (weight : K → ℕ)
    (capacity : ℕ)
    (c : K → G.Coloring (Fin q))
    (a : K → Fin q)
    (hI : ∀ j : Fin (tau G q), G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (Fin q), ∀ apex : Fin q,
        ∃ j : Fin (tau G q), ∀ b : Fin q, b ≠ apex →
          ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hsupport :
      ∀ l : L, ∀ p : K,
        (∀ b : Fin q, b ≠ a p → ∃ x : V, x ∈ M l ∧ c p x = b) →
        p ∈ A l)
    (hcapacity : ∀ l : L, (∑ p ∈ A l, weight p) ≤ capacity) :
    (∑ p : K, weight p) ≤ tau G q * capacity := by
  have hbound :=
    weight_sum_le_cover_mul_capacity
      G I M A weight capacity q c a hI hcover hcomplete hsupport hcapacity
  simpa only [Fintype.card_fin] using hbound

end MathFleetColorCover



/-!
# A certificate excluding every homomorphic compression

If each distinct pair is adjacent or joined by a three-edge walk, any
adjacency-preserving map into a triangle-free graph must be injective.
Collapsing the endpoints of that walk would create a triangle.  The
source need not be finite or triangle-free for this implication.
-/

namespace MathFleetColorCover

universe u_compression v_compression

theorem injective_of_adj_or_three_edges
    {V : Type u_compression} {W : Type v_compression}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hH : H.CliqueFree 3)
    (hpaths : ∀ u v : V, u ≠ v →
      G.Adj u v ∨ ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v)
    (f : V → W)
    (hmap : ∀ u v : V, G.Adj u v → H.Adj (f u) (f v)) :
    Function.Injective f := by
  classical
  intro u v heq
  by_contra huv
  rcases hpaths u v huv with hadj | ⟨x, y, hux, hxy, hyv⟩
  · exact H.ne_of_adj (hmap u v hadj) heq
  · have hyu : H.Adj (f y) (f u) := by
      rw [heq]
      exact hmap y v hyv
    exact hH {f u, f x, f y}
      (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hmap u x hux, hyu.symm, hmap x y hxy⟩)

theorem card_le_triangle_free_target_of_adj_or_three_edges
    {V : Type u_compression} {W : Type v_compression}
    [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hH : H.CliqueFree 3)
    (hpaths : ∀ u v : V, u ≠ v →
      G.Adj u v ∨ ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v)
    (f : V → W)
    (hmap : ∀ u v : V, G.Adj u v → H.Adj (f u) (f v)) :
    Fintype.card V ≤ Fintype.card W :=
  Fintype.card_le_of_injective f
    (injective_of_adj_or_three_edges G H hH hpaths f hmap)

end MathFleetColorCover


namespace MathFleetColorCoverAudit

universe u_guard v_guard w_guard

theorem coloring_exists_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (α : Type w_guard) :
    _root_.Nonempty ((_root_.MathFleetColorCover.extension G I).Coloring α) ↔
      ∃ c : G.Coloring α, ∃ a : α, ∀ j : J, ∃ b : α,
        b ≠ a ∧ ∀ v : V, v ∈ I j → c v ≠ b :=
  _root_.MathFleetColorCover.coloring_exists_iff G I α

theorem not_coloring_exists_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (α : Type w_guard) :
    ¬ _root_.Nonempty ((_root_.MathFleetColorCover.extension G I).Coloring α) ↔
      ∀ c : G.Coloring α, ∀ a : α, ∃ j : J, ∀ b : α,
        b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.not_coloring_exists_iff G I α

theorem colorable_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (k : _root_.Nat) :
    (_root_.MathFleetColorCover.extension G I).Colorable k ↔
      ∃ c : G.Coloring (_root_.Fin k), ∃ a : _root_.Fin k,
        ∀ j : J, ∃ b : _root_.Fin k,
          b ≠ a ∧ ∀ v : V, v ∈ I j → c v ≠ b :=
  _root_.MathFleetColorCover.colorable_iff G I k

theorem not_colorable_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (k : _root_.Nat) :
    ¬ (_root_.MathFleetColorCover.extension G I).Colorable k ↔
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j : J, ∀ b : _root_.Fin k,
          b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.not_colorable_iff G I k

theorem colorable_succ
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    {k : _root_.Nat} (hk : 0 < k) (hc : G.Colorable k) :
    (_root_.MathFleetColorCover.extension G I).Colorable (k + 1) :=
  _root_.MathFleetColorCover.colorable_succ G I hk hc

theorem chromaticNumber_eq_succ_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    {k : _root_.Nat} (hk : 0 < k) (hc : G.Colorable k) :
    (_root_.MathFleetColorCover.extension G I).chromaticNumber = (k : ℕ∞) + 1 ↔
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j : J, ∀ b : _root_.Fin k,
          b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.chromaticNumber_eq_succ_iff G I hk hc

theorem cliqueFree_three
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    (hG : G.CliqueFree 3) (hI : ∀ j : J, G.IsIndepSet (I j)) :
    (_root_.MathFleetColorCover.extension G I).CliqueFree 3 :=
  _root_.MathFleetColorCover.cliqueFree_three G I hG hI

theorem cliqueFree_three_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) :
    (_root_.MathFleetColorCover.extension G I).CliqueFree 3 ↔
      G.CliqueFree 3 ∧ ∀ j : J, G.IsIndepSet (I j) :=
  _root_.MathFleetColorCover.cliqueFree_three_iff G I

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_reverse_guard

theorem decomposition_iso
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) :
    _root_.Nonempty (
      _root_.SimpleGraph.Iso
        (_root_.MathFleetColorCover.extension
          (_root_.MathFleetColorCover.baseAt G a)
          (_root_.MathFleetColorCover.neighborhoodsAt G a)) G) :=
  _root_.MathFleetColorCover.decomposition_iso G a hN

theorem colorable_at_iff
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : _root_.Nat) :
    G.Colorable k ↔
      ∃ c : (_root_.MathFleetColorCover.baseAt G a).Coloring (_root_.Fin k),
        ∃ b : _root_.Fin k,
          ∀ j : _root_.MathFleetColorCover.CloneAt G a, ∃ d : _root_.Fin k,
            d ≠ b ∧ ∀ x : _root_.MathFleetColorCover.OriginalAt G a,
              x ∈ _root_.MathFleetColorCover.neighborhoodsAt G a j → c x ≠ d :=
  _root_.MathFleetColorCover.colorable_at_iff G a hN k

theorem not_colorable_at_iff
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : _root_.Nat) :
    ¬ G.Colorable k ↔
      ∀ c : (_root_.MathFleetColorCover.baseAt G a).Coloring (_root_.Fin k),
        ∀ b : _root_.Fin k,
          ∃ j : _root_.MathFleetColorCover.CloneAt G a,
            ∀ d : _root_.Fin k, d ≠ b →
              ∃ x : _root_.MathFleetColorCover.OriginalAt G a,
                x ∈ _root_.MathFleetColorCover.neighborhoodsAt G a j ∧ c x = d :=
  _root_.MathFleetColorCover.not_colorable_at_iff G a hN k

theorem card_decomposition
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    [_root_.Fintype (_root_.MathFleetColorCover.OriginalAt G a)]
    [_root_.Fintype (_root_.MathFleetColorCover.CloneAt G a)] :
    _root_.Fintype.card V =
      _root_.Fintype.card (_root_.MathFleetColorCover.OriginalAt G a) +
      _root_.Fintype.card (_root_.MathFleetColorCover.CloneAt G a) + 1 :=
  _root_.MathFleetColorCover.card_decomposition G a

theorem base_chromaticNumber_eq_of_vertex_critical
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a))
    {k : _root_.Nat} (hk : 0 < k)
    (hG : ¬ G.Colorable (k + 1))
    (hdelete : (G.induce {x : V | x ≠ a}).Colorable (k + 1)) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_vertex_critical
    G a hN hk hG hdelete

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_minimal_guard

theorem deletion_colorable_of_order_minimality
    {V : Type u_minimal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    (k : _root_.Nat)
    (htriangle : G.CliqueFree 3)
    (hsmall :
      ∀ n : _root_.Nat, n < _root_.Fintype.card V →
        ∀ H : _root_.SimpleGraph (_root_.Fin n),
          H.CliqueFree 3 → H.Colorable k) :
    (G.induce {x : V | x ≠ a}).Colorable k :=
  _root_.MathFleetColorCover.deletion_colorable_of_order_minimality
    G a k htriangle hsmall

theorem base_chromaticNumber_eq_of_order_minimality
    {V : Type u_minimal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hsmall :
      ∀ n : _root_.Nat, n < _root_.Fintype.card V →
        ∀ H : _root_.SimpleGraph (_root_.Fin n),
          H.CliqueFree 3 → H.Colorable (k + 1)) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_order_minimality
    G a hk htriangle hnot hsmall

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_exact_guard

theorem exists_exact_successor_subgraph
    {n : _root_.Nat}
    (G : _root_.SimpleGraph (_root_.Fin n))
    (k : _root_.Nat) (hk : 1 ≤ k)
    (hnot : ¬ G.Colorable k) :
    ∃ H : _root_.SimpleGraph (_root_.Fin n),
      H ≤ G ∧ H.chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.exists_exact_successor_subgraph G k hk hnot

theorem smaller_colorable_of_exact_order_bound
    (k M : _root_.Nat) (hk : 1 ≤ k)
    (hbound :
      ∀ n : _root_.Nat, ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = (k : ℕ∞) + 1 → M ≤ n) :
    ∀ n : _root_.Nat, n < M →
      ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 → H.Colorable k :=
  _root_.MathFleetColorCover.smaller_colorable_of_exact_order_bound
    k M hk hbound

theorem base_chromaticNumber_eq_of_exact_order_minimality
    {V : Type u_exact_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hbound :
      ∀ n : _root_.Nat, ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1 →
            _root_.Fintype.card V ≤ n) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_exact_order_minimality
    G a hk htriangle hnot hbound

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_literal_guard

theorem base_chromaticNumber_eq_of_literal_minimum
    {V : Type u_literal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (horder :
      _root_.Fintype.card V =
        _root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1}) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_literal_minimum
    G a hk htriangle hnot horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_neighborhood_guard

theorem full_neighborhood_cover
    {V : Type u_neighborhood_guard}
    (G : _root_.SimpleGraph V)
    {k : _root_.Nat}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
      ∃ v : V, ∀ b : _root_.Fin k, b ≠ a →
        ∃ x : V, x ∈ G.neighborSet v ∧ c x = b :=
  _root_.MathFleetColorCover.full_neighborhood_cover G hchromatic

theorem full_neighborhood_extension
    {V : Type u_neighborhood_guard}
    (G : _root_.SimpleGraph V)
    {k : _root_.Nat}
    (hk : 0 < k)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    (_root_.MathFleetColorCover.extension G
      (fun v : V => G.neighborSet v)).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.full_neighborhood_extension G hk hchromatic

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_finite_cover_guard

theorem independent_cover_card
    {V : Type u_finite_cover_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    {k : _root_.Nat}
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∃ I : _root_.Fin (_root_.Fintype.card V) → _root_.Set V,
      (∀ j, G.IsIndepSet (I j)) ∧
      (∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b) :=
  _root_.MathFleetColorCover.independent_cover_card G htriangle hchromatic

theorem tau_le_of_independent_cover
    {V : Type u_finite_cover_guard}
    (G : _root_.SimpleGraph V)
    {k m : _root_.Nat}
    (hcover :
      ∃ I : _root_.Fin m → _root_.Set V,
        (∀ j, G.IsIndepSet (I j)) ∧
        (∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :
    _root_.MathFleetColorCover.tau G k ≤ m :=
  _root_.MathFleetColorCover.tau_le_of_independent_cover G hcover

theorem independent_cover_at_tau
    {V : Type u_finite_cover_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    {k : _root_.Nat}
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∃ I : _root_.Fin (_root_.MathFleetColorCover.tau G k) → _root_.Set V,
      (∀ j, G.IsIndepSet (I j)) ∧
      (∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b) :=
  _root_.MathFleetColorCover.independent_cover_at_tau G htriangle hchromatic

theorem tau_le_card
    {V : Type u_finite_cover_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    {k : _root_.Nat}
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    _root_.MathFleetColorCover.tau G k ≤ _root_.Fintype.card V :=
  _root_.MathFleetColorCover.tau_le_card G htriangle hchromatic

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_transport_guard v_transport_guard w_transport_guard

theorem independent_cover_of_finite_family
    {V : Type u_transport_guard}
    {J : Type v_transport_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    [_root_.Fintype J]
    {k : _root_.Nat}
    (hindependent : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j : J, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b) :
    ∃ I' : _root_.Fin (_root_.Fintype.card J) → _root_.Set V,
      (∀ j, G.IsIndepSet (I' j)) ∧
      (∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : V, x ∈ I' j ∧ c x = b) :=
  _root_.MathFleetColorCover.independent_cover_of_finite_family
    G I hindependent hcover

theorem independent_cover_map_iso
    {V : Type u_transport_guard}
    {W : Type w_transport_guard}
    (G : _root_.SimpleGraph V)
    (H : _root_.SimpleGraph W)
    (e : G ≃g H)
    {k m : _root_.Nat}
    (hcover :
      ∃ I : _root_.Fin m → _root_.Set V,
        (∀ j, G.IsIndepSet (I j)) ∧
        (∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :
    ∃ I : _root_.Fin m → _root_.Set W,
      (∀ j, H.IsIndepSet (I j)) ∧
      (∀ c : H.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : W, x ∈ I j ∧ c x = b) :=
  _root_.MathFleetColorCover.independent_cover_map_iso G H e hcover

theorem triangle_free_exact_witness
    (k : _root_.Nat) :
    ∃ n : _root_.Nat, ∃ G : _root_.SimpleGraph (_root_.Fin n),
      G.CliqueFree 3 ∧
        G.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) :=
  _root_.MathFleetColorCover.triangle_free_exact_witness k

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

theorem literal_minimum_cover_recurrence
    {k : _root_.Nat}
    (hk : 0 < k) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧
          H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1}) =
      1 + _root_.InfSet.sInf {m : _root_.Nat |
        ∃ n : _root_.Nat, ∃ F : _root_.SimpleGraph (_root_.Fin n),
          F.CliqueFree 3 ∧
            F.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) ∧
              m = n + _root_.InfSet.sInf {r : _root_.Nat |
                ∃ I : _root_.Fin r → _root_.Set (_root_.Fin n),
                  (∀ j, F.IsIndepSet (I j)) ∧
                  (∀ c : F.Coloring (_root_.Fin (k + 1)),
                    ∀ a : _root_.Fin (k + 1),
                    ∃ j, ∀ b : _root_.Fin (k + 1), b ≠ a →
                      ∃ x : _root_.Fin n, x ∈ I j ∧ c x = b)}} :=
  _root_.MathFleetColorCover.literal_minimum_cover_recurrence hk

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_minimum_decomposition_guard

theorem tau_base_eq_clone_card_of_literal_minimum
    {V : Type u_minimum_decomposition_guard}
    (G : _root_.SimpleGraph V)
    (a : V)
    [_root_.Fintype V]
    [_root_.Fintype (_root_.MathFleetColorCover.OriginalAt G a)]
    [_root_.Fintype (_root_.MathFleetColorCover.CloneAt G a)]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (horder :
      _root_.Fintype.card V =
        _root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1}) :
    (_root_.InfSet.sInf {r : _root_.Nat |
      ∃ I : _root_.Fin r →
          _root_.Set (_root_.MathFleetColorCover.OriginalAt G a),
        (∀ j, (_root_.MathFleetColorCover.baseAt G a).IsIndepSet (I j)) ∧
        (∀ c : (_root_.MathFleetColorCover.baseAt G a).Coloring
            (_root_.Fin (k + 1)),
          ∀ color : _root_.Fin (k + 1),
          ∃ j, ∀ b : _root_.Fin (k + 1), b ≠ color →
            ∃ x : _root_.MathFleetColorCover.OriginalAt G a,
              x ∈ I j ∧ c x = b)}) =
      _root_.Fintype.card (_root_.MathFleetColorCover.CloneAt G a) :=
  _root_.MathFleetColorCover.tau_base_eq_clone_card_of_literal_minimum
    G a hk htriangle hnot horder

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

theorem literal_cover_budget_iff
    {k : _root_.Nat}
    (hk : 0 < k)
    (weight budget : _root_.Nat) :
    weight *
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1}) ≤ budget ↔
      ∃ n r : _root_.Nat, ∃ F : _root_.SimpleGraph (_root_.Fin n),
        F.CliqueFree 3 ∧
          F.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) ∧
            (∃ I : _root_.Fin r → _root_.Set (_root_.Fin n),
              (∀ j, F.IsIndepSet (I j)) ∧
              (∀ c : F.Coloring (_root_.Fin (k + 1)),
                ∀ a : _root_.Fin (k + 1),
                ∃ j, ∀ b : _root_.Fin (k + 1), b ≠ a →
                  ∃ x : _root_.Fin n, x ∈ I j ∧ c x = b)) ∧
              weight * (n + r + 1) ≤ budget :=
  _root_.MathFleetColorCover.literal_cover_budget_iff hk weight budget

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_blowup_guard v_blowup_guard

theorem independent_cover_comap_iff_of_surjective
    {V : Type u_blowup_guard}
    {W : Type v_blowup_guard}
    (G : _root_.SimpleGraph V)
    (p : W → V)
    (hp : _root_.Function.Surjective p)
    (k m : _root_.Nat) :
    (∃ I : _root_.Fin m → _root_.Set W,
      (∀ j, (G.comap p).IsIndepSet (I j)) ∧
      (∀ c : (G.comap p).Coloring (_root_.Fin k),
        ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : W, x ∈ I j ∧ c x = b)) ↔
      (∃ I : _root_.Fin m → _root_.Set V,
        (∀ j, G.IsIndepSet (I j)) ∧
        (∀ c : G.Coloring (_root_.Fin k),
          ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :=
  _root_.MathFleetColorCover.independent_cover_comap_iff_of_surjective
    G p hp k m

theorem tau_comap_eq_of_surjective
    {V : Type u_blowup_guard}
    {W : Type v_blowup_guard}
    (G : _root_.SimpleGraph V)
    (p : W → V)
    (hp : _root_.Function.Surjective p)
    (k : _root_.Nat) :
    (_root_.InfSet.sInf {m : _root_.Nat |
      ∃ I : _root_.Fin m → _root_.Set W,
        (∀ j, (G.comap p).IsIndepSet (I j)) ∧
        (∀ c : (G.comap p).Coloring (_root_.Fin k),
          ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : W, x ∈ I j ∧ c x = b)}) =
      (_root_.InfSet.sInf {m : _root_.Nat |
        ∃ I : _root_.Fin m → _root_.Set V,
          (∀ j, G.IsIndepSet (I j)) ∧
          (∀ c : G.Coloring (_root_.Fin k),
            ∀ a : _root_.Fin k,
            ∃ j, ∀ b : _root_.Fin k, b ≠ a →
              ∃ x : V, x ∈ I j ∧ c x = b)}) :=
  _root_.MathFleetColorCover.tau_comap_eq_of_surjective G p hp k

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_isolated_guard v_isolated_guard

theorem independent_cover_isolated_extension_iff
    {V : Type u_isolated_guard}
    (G : _root_.SimpleGraph V)
    (W : Type v_isolated_guard)
    (k m : _root_.Nat) :
    (∃ I : _root_.Fin m → _root_.Set (_root_.Sum V W),
      (∀ j, (_root_.MathFleetColorCover.isolatedExtension G W).IsIndepSet (I j)) ∧
      (∀ c : (_root_.MathFleetColorCover.isolatedExtension G W).Coloring
          (_root_.Fin k),
        ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : _root_.Sum V W, x ∈ I j ∧ c x = b)) ↔
      (∃ I : _root_.Fin m → _root_.Set V,
        (∀ j, G.IsIndepSet (I j)) ∧
        (∀ c : G.Coloring (_root_.Fin k),
          ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :=
  _root_.MathFleetColorCover.independent_cover_isolated_extension_iff G W k m

theorem tau_isolated_extension
    {V : Type u_isolated_guard}
    (G : _root_.SimpleGraph V)
    (W : Type v_isolated_guard)
    (k : _root_.Nat) :
    (_root_.InfSet.sInf {m : _root_.Nat |
      ∃ I : _root_.Fin m → _root_.Set (_root_.Sum V W),
        (∀ j, (_root_.MathFleetColorCover.isolatedExtension G W).IsIndepSet (I j)) ∧
        (∀ c : (_root_.MathFleetColorCover.isolatedExtension G W).Coloring
            (_root_.Fin k),
          ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : _root_.Sum V W, x ∈ I j ∧ c x = b)}) =
      (_root_.InfSet.sInf {m : _root_.Nat |
        ∃ I : _root_.Fin m → _root_.Set V,
          (∀ j, G.IsIndepSet (I j)) ∧
          (∀ c : G.Coloring (_root_.Fin k),
            ∀ a : _root_.Fin k,
            ∃ j, ∀ b : _root_.Fin k, b ≠ a →
              ∃ x : V, x ∈ I j ∧ c x = b)}) :=
  _root_.MathFleetColorCover.tau_isolated_extension G W k

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_deletion_guard

theorem colorable_succ_of_independent_complement
    {V : Type u_deletion_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    {k : _root_.Nat}
    (hS : G.IsIndepSet S)
    (hc : (G.induce Sᶜ).Colorable k) :
    G.Colorable (k + 1) :=
  _root_.MathFleetColorCover.colorable_succ_of_independent_complement G S hS hc

theorem not_colorable_independent_complement
    {V : Type u_deletion_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    (k : _root_.Nat)
    (hS : G.IsIndepSet S)
    (hnot : ¬ G.Colorable (k + 1)) :
    ¬ (G.induce Sᶜ).Colorable k :=
  _root_.MathFleetColorCover.not_colorable_independent_complement G S k hS hnot

theorem literal_minimum_le_card_independent_complement
    {V : Type u_deletion_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype {x : V // x ∉ S}]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hS : G.IsIndepSet S)
    (hnot : ¬ G.Colorable (k + 1)) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧
          H.chromaticNumber = (k : ℕ∞) + 1}) ≤
      _root_.Fintype.card {x : V // x ∉ S} :=
  _root_.MathFleetColorCover.literal_minimum_le_card_independent_complement
    G S hk htriangle hS hnot

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_incidence_guard v_incidence_guard

theorem independent_cover_independent_set_bound
    {V : Type u_incidence_guard}
    {J : Type v_incidence_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : G.IsIndepSet S) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + _root_.Nat.card S ≤
      _root_.Fintype.card V + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_independent_set_bound
    G I S hk htriangle hI hcover hS

theorem independent_cover_incidence_bound
    {V : Type u_incidence_guard}
    {J : Type v_incidence_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : G.IsIndepSet S) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + _root_.Nat.card S ≤
      _root_.Fintype.card V +
        _root_.Nat.card {j : J // (I j ∩ S).Nonempty} + 1 :=
  _root_.MathFleetColorCover.independent_cover_incidence_bound
    G I S hk htriangle hI hcover hS

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_incidence_guard v_incidence_guard

theorem independent_cover_excess_bound
    {V : Type u_incidence_guard}
    {J : Type v_incidence_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : G.IsIndepSet S)
    (horder :
      _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    _root_.Nat.card S ≤ t + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_excess_bound
    G I S hk htriangle hI hcover hS horder

theorem independent_cover_incidence_excess_bound
    {V : Type u_incidence_guard}
    {J : Type v_incidence_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : G.IsIndepSet S)
    (horder :
      _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    _root_.Nat.card S ≤
      t + _root_.Nat.card {j : J // (I j ∩ S).Nonempty} + 1 :=
  _root_.MathFleetColorCover.independent_cover_incidence_excess_bound
    G I S hk htriangle hI hcover hS horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_degree_guard v_degree_guard

theorem literal_minimum_add_neighbor_card_le
    {V : Type u_degree_guard}
    (G : _root_.SimpleGraph V)
    (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1)) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
      _root_.Nat.card (G.neighborSet a) + 1 ≤ _root_.Fintype.card V :=
  _root_.MathFleetColorCover.literal_minimum_add_neighbor_card_le
    G a hk htriangle hnot

theorem independent_cover_original_incidence_bound
    {V : Type u_degree_guard}
    {J : Type v_degree_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (x : V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ index : J, G.IsIndepSet (I index))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ index : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ v : V, v ∈ I index ∧ c v = b) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
      _root_.Nat.card (G.neighborSet x) +
        _root_.Nat.card {j : J // x ∈ I j} ≤
          _root_.Fintype.card V + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_original_incidence_bound
    G I x hk htriangle hI hcover

theorem independent_cover_neighborhood_size_bound
    {V : Type u_degree_guard}
    {J : Type v_degree_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (j : J)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ index : J, G.IsIndepSet (I index))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ index : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ v : V, v ∈ I index ∧ c v = b) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
      _root_.Nat.card (I j) + 1 ≤
        _root_.Fintype.card V + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_neighborhood_size_bound
    G I j hk htriangle hI hcover

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_degree_excess_guard v_degree_excess_guard

theorem independent_cover_original_incidence_excess_bound
    {V : Type u_degree_excess_guard}
    {J : Type v_degree_excess_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (x : V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ index : J, G.IsIndepSet (I index))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ index : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ v : V, v ∈ I index ∧ c v = b)
    (horder :
      _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    _root_.Nat.card (G.neighborSet x) +
      _root_.Nat.card {j : J // x ∈ I j} ≤
        t + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_original_incidence_excess_bound
    G I x hk htriangle hI hcover horder

theorem independent_cover_neighborhood_excess_bound
    {V : Type u_degree_excess_guard}
    {J : Type v_degree_excess_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (j : J)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ index : J, G.IsIndepSet (I index))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ index : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ v : V, v ∈ I index ∧ c v = b)
    (horder :
      _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    _root_.Nat.card (I j) + 1 ≤ t + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_neighborhood_excess_bound
    G I j hk htriangle hI hcover horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_private_guard

theorem minimum_cover_private_requirement
    {V : Type u_private_guard}
    (G : _root_.SimpleGraph V)
    (k : _root_.Nat)
    (I : _root_.Fin (_root_.MathFleetColorCover.tau G k) → _root_.Set V)
    (hI : ∀ i : _root_.Fin (_root_.MathFleetColorCover.tau G k),
      G.IsIndepSet (I i))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ i : _root_.Fin (_root_.MathFleetColorCover.tau G k),
          ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : V, x ∈ I i ∧ c x = b)
    (j : _root_.Fin (_root_.MathFleetColorCover.tau G k)) :
    ∃ c : G.Coloring (_root_.Fin k), ∃ a : _root_.Fin k,
      ∀ i : _root_.Fin (_root_.MathFleetColorCover.tau G k),
        (∀ b : _root_.Fin k, b ≠ a →
          ∃ x : V, x ∈ I i ∧ c x = b) ↔ i = j :=
  _root_.MathFleetColorCover.minimum_cover_private_requirement G k I hI hcover j

theorem palette_le_card_add_one_of_hits_except
    {V : Type u_private_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    {k : _root_.Nat}
    (c : G.Coloring (_root_.Fin k))
    (a : _root_.Fin k)
    (hhit : ∀ b : _root_.Fin k, b ≠ a →
      ∃ x : V, x ∈ S ∧ c x = b) :
    k ≤ _root_.Nat.card S + 1 :=
  _root_.MathFleetColorCover.palette_le_card_add_one_of_hits_except G S c a hhit

theorem minimum_cover_neighborhood_size
    {V : Type u_private_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    (k : _root_.Nat)
    (I : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1)) → _root_.Set V)
    (hI : ∀ i : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1)),
      G.IsIndepSet (I i))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ i : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1)),
          ∀ b : _root_.Fin (k + 1), b ≠ a →
            ∃ x : V, x ∈ I i ∧ c x = b)
    (j : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1))) :
    k ≤ _root_.Nat.card (I j) :=
  _root_.MathFleetColorCover.minimum_cover_neighborhood_size G k I hI hcover j

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

open scoped BigOperators

universe u_sum_guard v_sum_guard

theorem sum_cover_incidence_eq_sum_neighborhood_card
    {V : Type u_sum_guard}
    {J : Type v_sum_guard}
    (I : J → _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J] :
    (∑ x : V, _root_.Nat.card {j : J // x ∈ I j}) =
      ∑ j : J, _root_.Nat.card (I j) :=
  _root_.MathFleetColorCover.sum_cover_incidence_eq_sum_neighborhood_card I

theorem independent_cover_total_incidence_excess_bound
    {V : Type u_sum_guard}
    {J : Type v_sum_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (horder : _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    (∑ x : V, _root_.Nat.card (G.neighborSet x)) +
      (∑ j : J, _root_.Nat.card (I j)) ≤
        _root_.Fintype.card V * (t + _root_.Fintype.card J) :=
  _root_.MathFleetColorCover.independent_cover_total_incidence_excess_bound
    G I hk htriangle hI hcover horder

theorem minimum_cover_total_degree_excess_bound
    {V : Type u_sum_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    {k t : _root_.Nat}
    (I : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1)) → _root_.Set V)
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1)),
      G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (horder : _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    (∑ x : V, _root_.Nat.card (G.neighborSet x)) +
      _root_.MathFleetColorCover.tau G (k + 1) * k ≤
        _root_.Fintype.card V * (t + _root_.MathFleetColorCover.tau G (k + 1)) :=
  _root_.MathFleetColorCover.minimum_cover_total_degree_excess_bound
    G I hk htriangle hI hcover horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_edge_guard

theorem tau_edge_density_excess_bound
    {V : Type u_edge_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞) + 1)
    (horder : _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    2 * _root_.Nat.card G.edgeSet +
      _root_.MathFleetColorCover.tau G (k + 1) * k ≤
        _root_.Fintype.card V * (t + _root_.MathFleetColorCover.tau G (k + 1)) :=
  _root_.MathFleetColorCover.tau_edge_density_excess_bound
    G hk htriangle hchromatic horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_certificate_guard v_certificate_guard
universe w_certificate_guard z_certificate_guard

theorem card_le_cover_of_exclusive_requirements
    {V : Type u_certificate_guard}
    {J : Type v_certificate_guard}
    {K : Type w_certificate_guard}
    {L : Type z_certificate_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (M : L → _root_.Set V)
    [_root_.Fintype J]
    [_root_.Fintype K]
    (q : _root_.Nat)
    (c : K → G.Coloring (_root_.Fin q))
    (a : K → _root_.Fin q)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (_root_.Fin q), ∀ apex : _root_.Fin q,
        ∃ j : J, ∀ b : _root_.Fin q, b ≠ apex →
          ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : _root_.Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hexclusive :
      ∀ l : L, ∀ p r : K,
        (∀ b : _root_.Fin q, b ≠ a p → ∃ x : V, x ∈ M l ∧ c p x = b) →
        (∀ b : _root_.Fin q, b ≠ a r → ∃ x : V, x ∈ M l ∧ c r x = b) →
        p = r) :
    _root_.Fintype.card K ≤ _root_.Fintype.card J :=
  _root_.MathFleetColorCover.card_le_cover_of_exclusive_requirements
    G I M q c a hI hcover hcomplete hexclusive

theorem card_le_tau_of_exclusive_requirements
    {V : Type u_certificate_guard}
    {K : Type w_certificate_guard}
    {L : Type z_certificate_guard}
    (G : _root_.SimpleGraph V)
    (q : _root_.Nat)
    (I : _root_.Fin (_root_.MathFleetColorCover.tau G q) → _root_.Set V)
    (M : L → _root_.Set V)
    [_root_.Fintype K]
    (c : K → G.Coloring (_root_.Fin q))
    (a : K → _root_.Fin q)
    (hI : ∀ j : _root_.Fin (_root_.MathFleetColorCover.tau G q),
      G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (_root_.Fin q), ∀ apex : _root_.Fin q,
        ∃ j : _root_.Fin (_root_.MathFleetColorCover.tau G q),
          ∀ b : _root_.Fin q, b ≠ apex →
            ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : _root_.Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hexclusive :
      ∀ l : L, ∀ p r : K,
        (∀ b : _root_.Fin q, b ≠ a p → ∃ x : V, x ∈ M l ∧ c p x = b) →
        (∀ b : _root_.Fin q, b ≠ a r → ∃ x : V, x ∈ M l ∧ c r x = b) →
        p = r) :
    _root_.Fintype.card K ≤ _root_.MathFleetColorCover.tau G q :=
  _root_.MathFleetColorCover.card_le_tau_of_exclusive_requirements
    G q I M c a hI hcover hcomplete hexclusive

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

open scoped BigOperators

universe u_weight_guard v_weight_guard w_weight_guard z_weight_guard

theorem weight_sum_le_cover_mul_capacity
    {V : Type u_weight_guard}
    {J : Type v_weight_guard}
    {K : Type w_weight_guard}
    {L : Type z_weight_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (M : L → _root_.Set V)
    (A : L → _root_.Finset K)
    [_root_.Fintype J]
    [_root_.Fintype K]
    (weight : K → _root_.Nat)
    (capacity q : _root_.Nat)
    (c : K → G.Coloring (_root_.Fin q))
    (a : K → _root_.Fin q)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (_root_.Fin q), ∀ apex : _root_.Fin q,
        ∃ j : J, ∀ b : _root_.Fin q, b ≠ apex →
          ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : _root_.Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hsupport :
      ∀ l : L, ∀ p : K,
        (∀ b : _root_.Fin q, b ≠ a p →
          ∃ x : V, x ∈ M l ∧ c p x = b) → p ∈ A l)
    (hcapacity : ∀ l : L, (∑ p ∈ A l, weight p) ≤ capacity) :
    (∑ p : K, weight p) ≤ _root_.Fintype.card J * capacity :=
  _root_.MathFleetColorCover.weight_sum_le_cover_mul_capacity
    G I M A weight capacity q c a hI hcover hcomplete hsupport hcapacity

theorem weight_sum_le_tau_mul_capacity
    {V : Type u_weight_guard}
    {K : Type w_weight_guard}
    {L : Type z_weight_guard}
    (G : _root_.SimpleGraph V)
    (q : _root_.Nat)
    (I : _root_.Fin (_root_.MathFleetColorCover.tau G q) → _root_.Set V)
    (M : L → _root_.Set V)
    (A : L → _root_.Finset K)
    [_root_.Fintype K]
    (weight : K → _root_.Nat)
    (capacity : _root_.Nat)
    (c : K → G.Coloring (_root_.Fin q))
    (a : K → _root_.Fin q)
    (hI : ∀ j : _root_.Fin (_root_.MathFleetColorCover.tau G q),
      G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (_root_.Fin q), ∀ apex : _root_.Fin q,
        ∃ j : _root_.Fin (_root_.MathFleetColorCover.tau G q),
          ∀ b : _root_.Fin q, b ≠ apex →
            ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : _root_.Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hsupport :
      ∀ l : L, ∀ p : K,
        (∀ b : _root_.Fin q, b ≠ a p →
          ∃ x : V, x ∈ M l ∧ c p x = b) → p ∈ A l)
    (hcapacity : ∀ l : L, (∑ p ∈ A l, weight p) ≤ capacity) :
    (∑ p : K, weight p) ≤ _root_.MathFleetColorCover.tau G q * capacity :=
  _root_.MathFleetColorCover.weight_sum_le_tau_mul_capacity
    G q I M A weight capacity c a hI hcover hcomplete hsupport hcapacity

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_compression_guard v_compression_guard

theorem injective_of_adj_or_three_edges
    {V : Type u_compression_guard} {W : Type v_compression_guard}
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (hH : H.CliqueFree 3)
    (hpaths : ∀ u v : V, u ≠ v →
      G.Adj u v ∨ ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v)
    (f : V → W)
    (hmap : ∀ u v : V, G.Adj u v → H.Adj (f u) (f v)) :
    _root_.Function.Injective f :=
  _root_.MathFleetColorCover.injective_of_adj_or_three_edges
    G H hH hpaths f hmap

theorem card_le_triangle_free_target_of_adj_or_three_edges
    {V : Type u_compression_guard} {W : Type v_compression_guard}
    [_root_.Fintype V] [_root_.Fintype W]
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (hH : H.CliqueFree 3)
    (hpaths : ∀ u v : V, u ≠ v →
      G.Adj u v ∨ ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v)
    (f : V → W)
    (hmap : ∀ u v : V, G.Adj u v → H.Adj (f u) (f v)) :
    _root_.Fintype.card V ≤ _root_.Fintype.card W :=
  _root_.MathFleetColorCover.card_le_triangle_free_target_of_adj_or_three_edges
    G H hH hpaths f hmap

end MathFleetColorCoverAudit


#print axioms _root_.MathFleetColorCover.card_le_cover_of_exclusive_requirements
#print axioms _root_.MathFleetColorCoverAudit.card_le_cover_of_exclusive_requirements
#print axioms _root_.MathFleetColorCover.card_le_tau_of_exclusive_requirements
#print axioms _root_.MathFleetColorCoverAudit.card_le_tau_of_exclusive_requirements
#print axioms _root_.MathFleetColorCover.weight_sum_le_cover_mul_capacity
#print axioms _root_.MathFleetColorCoverAudit.weight_sum_le_cover_mul_capacity
#print axioms _root_.MathFleetColorCover.weight_sum_le_tau_mul_capacity
#print axioms _root_.MathFleetColorCoverAudit.weight_sum_le_tau_mul_capacity
#print axioms _root_.MathFleetColorCover.injective_of_adj_or_three_edges
#print axioms _root_.MathFleetColorCoverAudit.injective_of_adj_or_three_edges
#print axioms _root_.MathFleetColorCover.card_le_triangle_free_target_of_adj_or_three_edges
#print axioms _root_.MathFleetColorCoverAudit.card_le_triangle_free_target_of_adj_or_three_edges
