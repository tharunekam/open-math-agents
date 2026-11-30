import Mathlib

/-!
Public structural inputs extracted from the same-repository primitive soluble
permutation proof.  This candidate has not been compiled or kernel-checked.
The complete normal elementary-abelian construction is retained from the pinned
H3 source, with its private visibility removed and its namespace changed.
-/

namespace PrimitiveSolubleAction

open scoped Classical commutatorElement

variable {α : Type*}

/-- Transitivity of a concrete permutation subgroup. -/
def IsTransitive (D : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ x y : α, ∃ g : D, (g : Equiv.Perm α) x = y

/--
A primitive action is transitive and has no proper invariant equivalence relation
containing two distinct related points.  Faithfulness is built into the concrete
subgroup of permutations rather than supplied as an additional abstract action.
-/
def IsPrimitive (D : Subgroup (Equiv.Perm α)) : Prop :=
  IsTransitive D ∧
    ∀ s : Setoid α,
      (∀ (g : D) (x y : α), s.r x y →
        s.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y)) →
      (∃ x y : α, x ≠ y ∧ s.r x y) →
      ∀ u v : α, s.r u v

theorem exists_normal_elem_abelian {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : Nontrivial G) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup G),
      N.Normal ∧ N ≠ ⊥ ∧ (∀ x y : N, x * y = y * x) ∧ (∀ x : N, x ^ p = 1) := by
  have hex : ∃ m, derivedSeries G m = ⊥ := Group.IsSolvable.solvable
  let m := Nat.find hex
  have hm : derivedSeries G m = ⊥ := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, derivedSeries_zero] at hm
    obtain ⟨x, y, hxy⟩ := hG
    have hx : x = 1 := (Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top x))
    have hy : y = 1 := (Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top y))
    exact hxy (hx.trans hy.symm)
  let k := m - 1
  have hkm : k + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
  let A : Subgroup G := derivedSeries G k
  have hA_ne : A ≠ ⊥ := Nat.find_min hex (show k < m by omega)
  have hA_norm : A.Normal := derivedSeries_normal G k
  have hA_comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    intro x hx y hy
    have hcomm : ⁅x, y⁆ ∈ derivedSeries G (k + 1) := by
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hx hy
    rw [hkm, hm, Subgroup.mem_bot] at hcomm
    rw [commutatorElement_def] at hcomm
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hcomm]
      _ = y * x := one_mul _
  have hA_nontriv : Nontrivial A := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    exact hA_ne
  let _ : Fintype A := Fintype.ofFinite A
  have hcardA : 1 < Fintype.card A := Fintype.one_lt_card
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hcardA)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card (G := A) p hpdvd
  let N : Subgroup G := {
    carrier := {g : G | g ∈ A ∧ g ^ p = 1}
    one_mem' := ⟨A.one_mem, one_pow p⟩
    mul_mem' := fun {x y} hx hy => by
      refine ⟨A.mul_mem hx.1 hy.1, ?_⟩
      rw [(show Commute x y from hA_comm x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]
    inv_mem' := fun {x} hx => ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩
  }
  have hN_norm : N.Normal := {
    conj_mem := fun n hn g => by
      refine ⟨hA_norm.conj_mem n hn.1 g, ?_⟩
      rw [conj_pow, hn.2, mul_one, mul_inv_cancel]
  }
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have haN : (a : G) ∈ N := by
      refine ⟨a.2, ?_⟩
      have h1 : a ^ p = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
      have h2 := congrArg Subtype.val h1
      simpa using h2
    rw [hbot, Subgroup.mem_bot] at haN
    have ha1 : a = 1 := Subtype.ext haN
    rw [ha1, orderOf_one] at ha_ord
    exact hp.ne_one ha_ord.symm
  refine ⟨p, ⟨hp⟩, N, hN_norm, hN_ne, ?_, ?_⟩
  · intro x y
    exact Subtype.ext (hA_comm x.1 x.2.1 y.1 y.2.1)
  · intro x
    exact Subtype.ext x.2.2

/-- A transitive action on a nontrivial set has a nontrivial permutation group. -/
theorem nontrivial_of_transitive [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) (htrans : IsTransitive D) : Nontrivial D := by
  obtain ⟨x, y, hxy⟩ := (inferInstance : Nontrivial α)
  obtain ⟨g, hg⟩ := htrans x y
  refine ⟨⟨g, 1, ?_⟩⟩
  intro h1
  rw [h1] at hg
  exact hxy hg

/-- Every nontrivial normal subgroup of a primitive permutation group is transitive. -/
theorem normal_subgroup_transitive
    (D : Subgroup (Equiv.Perm α)) (hprim : IsPrimitive D)
    (N : Subgroup D) (hN : N.Normal) (hN_ne : N ≠ ⊥) :
    ∀ x y : α, ∃ g : N, ((g : D) : Equiv.Perm α) x = y := by
  let sN : Setoid α := {
    r := fun x y => ∃ g : N, ((g : D) : Equiv.Perm α) x = y
    iseqv := {
      refl := fun x => ⟨1, rfl⟩
      symm := fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, by
        rw [← hg]
        change (((g⁻¹ * g : N) : D) : Equiv.Perm α) x = x
        simp⟩
      trans := fun {x y z} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by
        change ((g₂ : D) : Equiv.Perm α) (((g₁ : D) : Equiv.Perm α) x) = z
        rw [h₁, h₂]⟩
    }
  }
  have hsN_inv : ∀ (g : D) (x y : α), sN.r x y →
      sN.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y) := by
    intro g x y ⟨a, ha⟩
    refine ⟨⟨g * a.1 * g⁻¹, hN.conj_mem a.1 a.2 g⟩, ?_⟩
    change ((g : Equiv.Perm α) (((a : D) : Equiv.Perm α)
      (((g⁻¹ : D) : Equiv.Perm α) ((g : Equiv.Perm α) x)))) =
        (g : Equiv.Perm α) y
    have hcancel : (((g⁻¹ : D) : Equiv.Perm α) ((g : Equiv.Perm α) x)) = x := by
      change ((g⁻¹ * g : D) : Equiv.Perm α) x = x
      simp
    rw [hcancel, ha]
  have hsN_nondiag : ∃ x y : α, x ≠ y ∧ sN.r x y := by
    have hexN : ∃ g : N, g ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hN_ne
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      exact congrArg Subtype.val (hall ⟨g, hg⟩)
    obtain ⟨g, hgne⟩ := hexN
    have hperm_ne : ((g : D) : Equiv.Perm α) ≠ 1 := by
      intro h1
      exact hgne (Subtype.ext (Subtype.ext h1))
    have hex_x : ∃ x : α, ((g : D) : Equiv.Perm α) x ≠ x := by
      by_contra hall
      push Not at hall
      apply hperm_ne
      ext x
      exact hall x
    obtain ⟨x, hx⟩ := hex_x
    exact ⟨x, ((g : D) : Equiv.Perm α) x, hx.symm, g, rfl⟩
  exact hprim.2 sN hsN_inv hsN_nondiag

/-- A finite nontrivial primitive soluble permutation group has a transitive elementary abelian normal subgroup. -/
theorem exists_normal_elem_abelian_transitive [Fintype α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D] (hprim : IsPrimitive D) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup D),
      N.Normal ∧ N ≠ ⊥ ∧ (∀ a b : N, a * b = b * a) ∧
      (∀ a : N, a ^ p = 1) ∧
      (∀ x y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x = y) := by
  obtain ⟨p, hp, N, hN, hN_ne, hcomm, hpow⟩ :=
    exists_normal_elem_abelian (G := D) (nontrivial_of_transitive D hprim.1)
  exact ⟨p, hp, N, hN, hN_ne, hcomm, hpow,
    normal_subgroup_transitive D hprim N hN hN_ne⟩

end PrimitiveSolubleAction
