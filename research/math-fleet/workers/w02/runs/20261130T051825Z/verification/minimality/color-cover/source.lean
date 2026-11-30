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
