import Mathlib

/-!
A small ordinary-generation bridge for the large-orbit research route.

This is an uncompiled source candidate, with no target solution declaration.
It exposes product decomposition and commutator membership directly.  In the
intended application they follow from normality, H K = G, and an abelian factor.
No finite-group rank or normal-generator count is substituted for a tuple.
-/

namespace LargeOrbitResearch

universe u v
variable {G : Type u} [Group G] {ι : Type v}

/-- All conjugates in the ambient group of members of a specified family. -/
def conjugateRange (x : ι → G) : Set G :=
  {y | ∃ g : G, ∃ i : ι, y = g * x i * g⁻¹}

/-- A subgroup containing H, L, and X contains every G-conjugate of X when
G = H K and the relevant K-commutators lie in L. -/
theorem conjugateRange_subset_of_commutator
    (L K H J : Subgroup G) (x : ι → G)
    (hHJ : H ≤ J) (hLJ : L ≤ J)
    (hxK : ∀ i, x i ∈ K) (hxJ : ∀ i, x i ∈ J)
    (hcomm : ∀ a : G, a ∈ K → ∀ b : G, b ∈ K →
      a * b * a⁻¹ * b⁻¹ ∈ L)
    (hcover : ∀ g : G, ∃ h : G, h ∈ H ∧
      ∃ k : G, k ∈ K ∧ g = h * k) :
    conjugateRange x ⊆ J := by
  rintro y ⟨g, i, rfl⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := hcover g
  have hc : k * x i * k⁻¹ * (x i)⁻¹ ∈ J :=
    hLJ (hcomm k hk (x i) (hxK i))
  have hkx : k * x i * k⁻¹ ∈ J := by
    have hm := J.mul_mem hc (hxJ i)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm
  have hm : h * (k * x i * k⁻¹) * h⁻¹ ∈ J :=
    J.mul_mem (J.mul_mem (hHJ hh) hkx) (J.inv_mem (hHJ hh))
  simpa only [mul_inv_rev, mul_assoc] using hm

/-- The one-step augmentation lemma: ordinary adjunction of X to a supplement
of K generates the full group modulo L.  Normality is not hidden in a rank
invariant; its two concrete consequences are explicit hypotheses. -/
theorem abelian_layer_augmentation
    (L K H : Subgroup G) (x : ι → G)
    (hxK : ∀ i, x i ∈ K)
    (hcomm : ∀ a : G, a ∈ K → ∀ b : G, b ∈ K →
      a * b * a⁻¹ * b⁻¹ ∈ L)
    (hcover : ∀ g : G, ∃ h : G, h ∈ H ∧
      ∃ k : G, k ∈ K ∧ g = h * k)
    (hgen : K ≤ L ⊔ Subgroup.closure (conjugateRange x)) :
    (H ⊔ Subgroup.closure (Set.range x)) ⊔ L = ⊤ := by
  let J : Subgroup G := (H ⊔ Subgroup.closure (Set.range x)) ⊔ L
  have hHJ : H ≤ J :=
    (le_sup_left : H ≤ H ⊔ Subgroup.closure (Set.range x)).trans le_sup_left
  have hLJ : L ≤ J := le_sup_right
  have hXJ : Subgroup.closure (Set.range x) ≤ J :=
    (le_sup_right : Subgroup.closure (Set.range x) ≤
      H ⊔ Subgroup.closure (Set.range x)).trans le_sup_left
  have hconj : Subgroup.closure (conjugateRange x) ≤ J := by
    apply Subgroup.closure_le.mpr
    exact conjugateRange_subset_of_commutator L K H J x hHJ hLJ hxK
      (fun i => hXJ (Subgroup.subset_closure ⟨i, rfl⟩)) hcomm hcover
  have hKJ : K ≤ J := hgen.trans (sup_le hLJ hconj)
  change J = ⊤
  apply le_antisymm le_top
  intro g _
  obtain ⟨h, hh, k, hk, rfl⟩ := hcover g
  exact J.mul_mem (hHJ hh) (hKJ hk)

end LargeOrbitResearch
