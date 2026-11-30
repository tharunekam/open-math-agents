
namespace MinimalBlockPrimitive

open BlockSystemCoordinates MinimalInvariantRelation

variable {α : Type*}

/-- The actual coordinates retain the quotient block as their second coordinate. -/
theorem coordinates_block
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (z : Fiber s (block s x₀) × Quotient s) :
    block s (coordinates D s hInv x₀ htrans z) = z.2 :=
  transporter_maps D s hInv x₀ htrans z.2 z.1

/-- Relatedness in s is exactly equality of the block coordinate. -/
theorem coordinates_same_block
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (u v : Fiber s (block s x₀) × Quotient s) :
    s.r (coordinates D s hInv x₀ htrans u) (coordinates D s hInv x₀ htrans v) ↔
      u.2 = v.2 := by
  constructor
  · intro h
    have hq : block s (coordinates D s hInv x₀ htrans u) =
        block s (coordinates D s hInv x₀ htrans v) := Quotient.sound h
    rw [coordinates_block D s hInv x₀ htrans u,
      coordinates_block D s hInv x₀ htrans v] at hq
    exact hq
  · intro h
    apply Quotient.exact
    change block s (coordinates D s hInv x₀ htrans u) =
      block s (coordinates D s hInv x₀ htrans v)
    rw [coordinates_block D s hInv x₀ htrans u,
      coordinates_block D s hInv x₀ htrans v, h]

/-- Every base fiber is nontrivial when the transitive relation is non-diagonal. -/
theorem baseFiber_nontrivial
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hNe : NonDiagonal s) : Nontrivial (Fiber s (block s x₀)) := by
  let e := coordinates D s hInv x₀ htrans
  obtain ⟨a, b, hab, hs⟩ := hNe
  have hs' : s.r (e (e.symm a)) (e (e.symm b)) := by
    simpa only [Equiv.apply_symm_apply] using hs
  have hblock : (e.symm a).2 = (e.symm b).2 :=
    (coordinates_same_block D s hInv x₀ htrans (e.symm a) (e.symm b)).1 hs'
  refine ⟨⟨(e.symm a).1, (e.symm b).1, ?_⟩⟩
  intro hfirst
  exact hab (e.symm.injective (Prod.ext hfirst hblock))

/--
The actual base-stabilizer image is primitive for a minimal non-diagonal
invariant relation. The local components are obtained from the group action.
-/
theorem baseImage_isPrimitive
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hMin : IsMinimal D s) :
    PrimitiveSolubleAction.IsPrimitive (baseImage D s hInv x₀) := by
  refine ⟨baseImage_transitive D s hInv x₀ htrans, ?_⟩
  intro t htInv htNe u v
  exact base_relation_universal_of_minimal D
    (baseImage D s hInv x₀) (quotientImage D s hInv) s hMin
    (coordinates D s hInv x₀ htrans)
    (coordinates_same_block D s hInv x₀ htrans)
    (uniform_transporter_equations D s hInv x₀ htrans)
    (block s x₀) t htInv htNe u v

/-- Non-diagonality supplies the bottom degree bound needed for factor chains. -/
theorem base_degree_two_le [Finite α]
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hNe : NonDiagonal s) : 2 ≤ Nat.card (Fiber s (block s x₀)) := by
  classical
  letI : Finite (Fiber s (block s x₀)) := fiber_finite s (block s x₀)
  letI : Nontrivial (Fiber s (block s x₀)) :=
    baseFiber_nontrivial D s hInv x₀ htrans hNe
  letI : Fintype (Fiber s (block s x₀)) := Fintype.ofFinite _
  have h : 1 < Fintype.card (Fiber s (block s x₀)) := Fintype.one_lt_card
  simpa only [Nat.card_eq_fintype_card] using h

/-- The quotient contains the block of the specified base point. -/
theorem quotient_degree_pos [Finite α] (s : Setoid α) (x₀ : α) :
    0 < Nat.card (Quotient s) := by
  classical
  letI : Finite (Quotient s) := quotient_finite s
  letI : Fintype (Quotient s) := Fintype.ofFinite _
  have h : 0 < Fintype.card (Quotient s) :=
    Fintype.card_pos_iff.mpr ⟨block s x₀⟩
  simpa only [Nat.card_eq_fintype_card] using h

/-- The quotient degree strictly decreases, including the one-block case. -/
theorem quotient_degree_lt [Finite α]
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hNe : NonDiagonal s) : Nat.card (Quotient s) < Nat.card α := by
  have hbase : 2 ≤ Nat.card (Fiber s (block s x₀)) :=
    base_degree_two_le D s hInv x₀ htrans hNe
  have hpos : 0 < Nat.card (Quotient s) := quotient_degree_pos s x₀
  have hprod := degree_product D s hInv x₀ htrans
  have hdouble : 2 * Nat.card (Quotient s) ≤ Nat.card α := by
    calc
      2 * Nat.card (Quotient s) ≤
          Nat.card (Fiber s (block s x₀)) * Nat.card (Quotient s) :=
        Nat.mul_le_mul_right (Nat.card (Quotient s)) hbase
      _ = Nat.card α := hprod
  omega

/--
A minimal relation and its actual nontrivial primitive bottom action are derived
from the finite transitive action. Minimality is not an input to this theorem.
-/
theorem exists_minimal_primitive_block [Finite α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α))
    (htrans : PrimitiveSolubleAction.IsTransitive D) (x₀ : α) :
    ∃ (s : Setoid α) (hInv : Invariant D s),
      IsMinimal D s ∧ Nontrivial (Fiber s (block s x₀)) ∧
      PrimitiveSolubleAction.IsPrimitive (baseImage D s hInv x₀) := by
  obtain ⟨s, hs⟩ := exists_minimal D
  exact ⟨s, hs.1, hs,
    baseFiber_nontrivial D s hs.1 x₀ htrans hs.2.1,
    baseImage_isPrimitive D s hs.1 x₀ htrans hs⟩

/--
The soluble case packages the actual primitive local group, soluble transitive
quotient, degree product, and strict quotient decrease for recursive use.
-/
theorem exists_minimal_soluble_primitive_decomposition [Finite α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (htrans : PrimitiveSolubleAction.IsTransitive D) (x₀ : α) :
    ∃ (s : Setoid α) (hInv : Invariant D s),
      IsMinimal D s ∧
      Nontrivial (Fiber s (block s x₀)) ∧
      PrimitiveSolubleAction.IsPrimitive (baseImage D s hInv x₀) ∧
      Group.IsSolvable (baseImage D s hInv x₀) ∧
      PrimitiveSolubleAction.IsTransitive (quotientImage D s hInv) ∧
      Group.IsSolvable (quotientImage D s hInv) ∧
      2 ≤ Nat.card (Fiber s (block s x₀)) ∧
      0 < Nat.card (Quotient s) ∧
      Nat.card (Quotient s) < Nat.card α ∧
      Nat.card (Fiber s (block s x₀)) * Nat.card (Quotient s) = Nat.card α := by
  obtain ⟨s, hs⟩ := exists_minimal D
  exact ⟨s, hs.1, hs,
    baseFiber_nontrivial D s hs.1 x₀ htrans hs.2.1,
    baseImage_isPrimitive D s hs.1 x₀ htrans hs,
    baseImage_isSolvable D s hs.1 x₀,
    quotientImage_transitive D s hs.1 htrans,
    quotientImage_isSolvable D s hs.1,
    base_degree_two_le D s hs.1 x₀ htrans hs.2.1,
    quotient_degree_pos s x₀,
    quotient_degree_lt D s hs.1 x₀ htrans hs.2.1,
    degree_product D s hs.1 x₀ htrans⟩

end MinimalBlockPrimitive
