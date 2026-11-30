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


#print axioms _root_.MathFleetColorCover.coloring_exists_iff
#print axioms _root_.MathFleetColorCoverAudit.coloring_exists_iff
#print axioms _root_.MathFleetColorCover.not_coloring_exists_iff
#print axioms _root_.MathFleetColorCoverAudit.not_coloring_exists_iff
#print axioms _root_.MathFleetColorCover.colorable_iff
#print axioms _root_.MathFleetColorCoverAudit.colorable_iff
#print axioms _root_.MathFleetColorCover.not_colorable_iff
#print axioms _root_.MathFleetColorCoverAudit.not_colorable_iff
#print axioms _root_.MathFleetColorCover.colorable_succ
#print axioms _root_.MathFleetColorCoverAudit.colorable_succ
#print axioms _root_.MathFleetColorCover.chromaticNumber_eq_succ_iff
#print axioms _root_.MathFleetColorCoverAudit.chromaticNumber_eq_succ_iff
#print axioms _root_.MathFleetColorCover.cliqueFree_three
#print axioms _root_.MathFleetColorCoverAudit.cliqueFree_three
#print axioms _root_.MathFleetColorCover.cliqueFree_three_iff
#print axioms _root_.MathFleetColorCoverAudit.cliqueFree_three_iff
