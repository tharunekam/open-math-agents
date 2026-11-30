
namespace LabelledOrbitFamilyCount

open scoped BigOperators

/-- The actual fiber of a quotient block of the labelled n-point set. -/
def Fiber {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s) :=
  {x : Fin n // Quotient.mk s x = q}

instance quotient_finite {n : ℕ} (s : Setoid (Fin n)) : Finite (Quotient s) := by
  classical
  letI : Fintype (Quotient s) := Quotient.fintype s
  infer_instance

instance fiber_finite {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s) :
    Finite (Fiber s q) := by
  change Finite {x : Fin n // Quotient.mk s x = q}
  infer_instance

instance fiber_nonempty {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s) :
    Nonempty (Fiber s q) := by
  obtain ⟨x, hx⟩ := LabelledPartitionCount.exists_quotient_representative s q
  exact ⟨⟨x, hx⟩⟩

/-- The dependent sum of the actual quotient fibers is the original labelled set. -/
def totalEquiv {n : ℕ} (s : Setoid (Fin n)) :
    (Σ q : Quotient s, Fiber s q) ≃ Fin n where
  toFun z := z.2.1
  invFun x := ⟨Quotient.mk s x, ⟨x, rfl⟩⟩
  left_inv := by
    rintro ⟨q, ⟨x, hx⟩⟩
    cases hx
    rfl
  right_inv := fun _ => rfl

theorem totalEquiv_apply {n : ℕ} (s : Setoid (Fin n))
    (z : Σ q : Quotient s, Fiber s q) : totalEquiv s z = z.2.1 := rfl

theorem totalEquiv_symm_apply {n : ℕ} (s : Setoid (Fin n)) (x : Fin n) :
    (totalEquiv s).symm x = ⟨Quotient.mk s x, ⟨x, rfl⟩⟩ := rfl

theorem total_card {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card (Σ q : Quotient s, Fiber s q) = n := by
  simpa only [Nat.card_fin] using Nat.card_congr (totalEquiv s)

/-- Fixed labels on each actual fiber are not additional index choices. -/
noncomputable def fiberLabel {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s) :
    Fin (Nat.card (Fiber s q)) ≃ Fiber s q := by
  letI : Fintype (Fiber s q) := Fintype.ofFinite _
  have hcard : Fintype.card (Fiber s q) = Nat.card (Fiber s q) := by
    simp only [Nat.card_eq_fintype_card]
  exact (Fintype.equivFinOfCardEq hcard).symm

theorem fiber_card_pos {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s) :
    0 < Nat.card (Fiber s q) := by
  letI : Fintype (Fiber s q) := Fintype.ofFinite _
  have h : 0 < Fintype.card (Fiber s q) := Fintype.card_pos
  simpa only [Nat.card_eq_fintype_card] using h

/-- The fiber degrees add to n, including the empty quotient at n=0. -/
theorem sum_fiber_cards {n : ℕ} (s : Setoid (Fin n)) [Fintype (Quotient s)] :
    (∑ q : Quotient s, Nat.card (Fiber s q)) = n := by
  classical
  letI : ∀ q : Quotient s, Fintype (Fiber s q) := fun q => Fintype.ofFinite _
  have h : Fintype.card (Σ q : Quotient s, Fiber s q) = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (totalEquiv s)
  simpa only [Fintype.card_sigma, Nat.card_eq_fintype_card] using h

/-- A product of factor bounds adds the actual degree weights. -/
theorem prod_le_two_pow_weighted_sum {ι : Type*}
    (s : Finset ι) (a m : ι → ℕ) (c : ℕ)
    (h : ∀ i : ι, a i ≤ 2 ^ (c * m i)) :
    (∏ i ∈ s, a i) ≤ 2 ^ (c * (∑ i ∈ s, m i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      calc
        a i * (∏ j ∈ s, a j) ≤
            2 ^ (c * m i) * 2 ^ (c * (∑ j ∈ s, m j)) := Nat.mul_le_mul (h i) ih
        _ = 2 ^ (c * (m i + ∑ j ∈ s, m j)) := by
          rw [← pow_add, Nat.mul_add]

/-- Each actual block chooses one of the proved transitive container indices. -/
abbrev ContainerChoices {n : ℕ} (s : Setoid (Fin n)) :=
  ∀ q : Quotient s, IteratedAffineContainers.Index (Nat.card (Fiber s q))

/-- Each block also records a permutation of its actual fiber. -/
abbrev PermutationChoices {n : ℕ} (s : Setoid (Fin n)) :=
  ∀ q : Quotient s, Equiv.Perm (Fiber s q)

abbrev LocalIndex {n : ℕ} (s : Setoid (Fin n)) :=
  ContainerChoices s × PermutationChoices s

instance container_choices_finite {n : ℕ} (s : Setoid (Fin n)) :
    Finite (ContainerChoices s) := inferInstance

instance permutation_choices_finite {n : ℕ} (s : Setoid (Fin n)) :
    Finite (PermutationChoices s) := inferInstance

instance local_index_finite {n : ℕ} (s : Setoid (Fin n)) :
    Finite (LocalIndex s) := inferInstance

/-- All fiber choices together contribute at most 2^(65*n); no fiber≥2 premise. -/
theorem card_container_choices_le {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card (ContainerChoices s) ≤ 2 ^ (65 * n) := by
  classical
  letI : Fintype (Quotient s) := Fintype.ofFinite _
  letI : ∀ q : Quotient s,
      Fintype (IteratedAffineContainers.Index (Nat.card (Fiber s q))) :=
    fun q => Fintype.ofFinite _
  have hcard : Nat.card (ContainerChoices s) =
      ∏ q : Quotient s, Nat.card (IteratedAffineContainers.Index (Nat.card (Fiber s q))) := by
    change Nat.card (∀ q : Quotient s,
      IteratedAffineContainers.Index (Nat.card (Fiber s q))) = _
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi]
  calc
    Nat.card (ContainerChoices s) =
        ∏ q : Quotient s, Nat.card (IteratedAffineContainers.Index (Nat.card (Fiber s q))) := hcard
    _ ≤ 2 ^ (65 * (∑ q : Quotient s, Nat.card (Fiber s q))) :=
      prod_le_two_pow_weighted_sum Finset.univ
        (fun q => Nat.card (IteratedAffineContainers.Index (Nat.card (Fiber s q))))
        (fun q => Nat.card (Fiber s q)) 65
        (fun q => IteratedAffineContainers.card_index_le (Nat.card (Fiber s q)))
    _ = 2 ^ (65 * n) := by rw [sum_fiber_cards s]

/-- Independent fiber permutations inject into all permutations of the n points. -/
theorem card_permutation_choices_le {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card (PermutationChoices s) ≤ Nat.factorial n := by
  calc
    Nat.card (PermutationChoices s) ≤ Nat.factorial (Nat.card (Σ q : Quotient s, Fiber s q)) :=
      LabelledPartitionCount.card_fiber_permutations_le_factorial (Quotient s) (Fiber s)
    _ = Nat.factorial n := by rw [total_card s]

theorem card_local_index_le {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card (LocalIndex s) ≤ 2 ^ (65 * n) * Nat.factorial n := by
  calc
    Nat.card (LocalIndex s) = Nat.card (ContainerChoices s) * Nat.card (PermutationChoices s) := by
      simp only [LocalIndex, Nat.card_prod]
    _ ≤ 2 ^ (65 * n) * Nat.factorial n :=
      Nat.mul_le_mul (card_container_choices_le s) (card_permutation_choices_le s)

instance setoids_finite (n : ℕ) : Finite (Setoid (Fin n)) :=
  LabelledPartitionCount.finite_setoids (Fin n)

/-- The concrete labelled index consists of an actual partition and actual local choices. -/
abbrev Index (n : ℕ) := Σ s : Setoid (Fin n), LocalIndex s

instance index_finite (n : ℕ) : Finite (Index n) := inferInstance

theorem card_index_le (n : ℕ) :
    Nat.card (Index n) ≤ n ^ n * Nat.factorial n * 2 ^ (65 * n) := by
  calc
    Nat.card (Index n) ≤ Nat.card (Setoid (Fin n)) * (2 ^ (65 * n) * Nat.factorial n) :=
      FiniteDependentFamilyCount.card_sigma_le_const (Setoid (Fin n))
        (fun s => LocalIndex s) (2 ^ (65 * n) * Nat.factorial n) (fun s => card_local_index_le s)
    _ ≤ n ^ n * (2 ^ (65 * n) * Nat.factorial n) :=
      Nat.mul_le_mul_right _ (LabelledPartitionCount.card_partitions_fin_le n)
    _ = n ^ n * Nat.factorial n * 2 ^ (65 * n) := by ring

/-- A singleton fiber uses the empty transitive degree chain. -/
theorem singleton_fiber_choice {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s)
    (hq : Nat.card (Fiber s q) = 1) :
    Nonempty (IteratedAffineContainers.Index (Nat.card (Fiber s q))) := by
  rw [hq]
  exact ⟨IteratedAffineContainers.emptyIndex⟩

/-- At degree zero the quotient has no blocks, so the local choice product is empty. -/
noncomputable def emptyIndex : Index 0 := by
  let s : Setoid (Fin 0) := {
    r := fun _ _ => True
    iseqv := {
      refl := fun _ => True.intro
      symm := fun {x y} _ => True.intro
      trans := fun {x y z} _ _ => True.intro
    }
  }
  have hnone : ∀ q : Quotient s, False := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    exact Fin.elim0 x
  exact ⟨s, (fun q => False.elim (hnone q)), (fun _ => 1)⟩

theorem card_index_zero : Nat.card (Index 0) = 1 := by
  letI : Fintype (Index 0) := Fintype.ofFinite _
  have hpos : 0 < Nat.card (Index 0) := by
    have h : 0 < Fintype.card (Index 0) := Fintype.card_pos_iff.mpr ⟨emptyIndex⟩
    simpa only [Nat.card_eq_fintype_card] using h
  have hupper : Nat.card (Index 0) ≤ 1 := by simpa using card_index_le 0
  omega

/-- Any actual builder on this concrete finite index inherits the same image bound. -/
theorem card_constructed_family_le {T : Type*} (n : ℕ) (build : Index n → T) :
    Nat.card (Set.range build) ≤ n ^ n * Nat.factorial n * 2 ^ (65 * n) :=
  (FiniteDependentFamilyCount.card_range_le (Index n) T build).trans (card_index_le n)

end LabelledOrbitFamilyCount
