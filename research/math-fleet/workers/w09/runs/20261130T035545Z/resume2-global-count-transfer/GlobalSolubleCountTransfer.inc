/-!
Global counting through the actual labelled orbit-preserving container family.

Only subgroups with the same actual orbits as their containing group occur in
local fibers. The final H2-shaped statement is conditional on the explicit
per-container count; no large-orbit generation theorem is assumed silently.
-/

namespace GlobalSolubleCountTransfer

open scoped Classical BigOperators
open OrbitContainerAssembly LabelledOrbitContainers

universe u v

/-- This is the exact local family required by the per-container count. -/
abbrev SameOrbitSubgroups {α : Type*} (C : Subgroup (Equiv.Perm α)) :=
  {D : Subgroup (Equiv.Perm α) // D ≤ C ∧ orbitRelation D = orbitRelation C}

abbrev SolubleSubgroups (n : ℕ) :=
  {D : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable D}

instance same_orbit_subgroups_finite {α : Type*} [Finite α]
    (C : Subgroup (Equiv.Perm α)) : Finite (SameOrbitSubgroups C) := inferInstance

instance soluble_subgroups_finite (n : ℕ) : Finite (SolubleSubgroups n) := inferInstance

/-- Choose one containing index with the same actual orbits. Remembering the
original ambient subgroup makes this dependent code injective. -/
theorem exists_injective_container_code (n : ℕ) :
    ∃ code : SolubleSubgroups n →
        Σ i : LabelledIndex n, SameOrbitSubgroups (container n i),
      Function.Injective code := by
  classical
  have hcover (D : SolubleSubgroups n) :
      ∃ i : LabelledIndex n,
        D.1 ≤ container n i ∧ orbitRelation D.1 = orbitRelation (container n i) := by
    letI : Group.IsSolvable D.1 := D.2
    obtain ⟨i, hi, horbit⟩ := covers_soluble_exact_orbit_relation D.1
    exact ⟨i, hi, horbit.symm⟩
  choose c hc using hcover
  let code : SolubleSubgroups n →
      Σ i : LabelledIndex n, SameOrbitSubgroups (container n i) :=
    fun D => ⟨c D, ⟨D.1, hc D⟩⟩
  refine ⟨code, ?_⟩
  intro D E h
  apply Subtype.ext
  exact congrArg
    (fun z : Σ i : LabelledIndex n, SameOrbitSubgroups (container n i) => z.2.1) h

theorem card_soluble_le_same_orbit_sigma (n : ℕ) :
    Nat.card (SolubleSubgroups n) ≤
      Nat.card (Σ i : LabelledIndex n, SameOrbitSubgroups (container n i)) := by
  obtain ⟨code, hcode⟩ := exists_injective_container_code n
  exact Nat.card_le_card_of_injective code hcode

/-- Real-valued uniform bounds can be summed over a finite dependent family.
No integrality or nonnegativity assumption on M is needed for this lemma. -/
theorem card_sigma_real_le_const (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] (M : ℝ)
    (hβ : ∀ i, (Nat.card (β i) : ℝ) ≤ M) :
    (Nat.card (Sigma β) : ℝ) ≤ (Nat.card ι : ℝ) * M := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite (β i)
  calc
    (Nat.card (Sigma β) : ℝ) = ∑ i : ι, (Nat.card (β i) : ℝ) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _i : ι, M := Finset.sum_le_sum (fun i _ => hβ i)
    _ = (Nat.card ι : ℝ) * M := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]

/-- The actual index bound multiplies a bound for the same-orbit fibers only. -/
theorem card_soluble_le_index_mul (n : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hlocal : ∀ i : LabelledIndex n,
      (Nat.card (SameOrbitSubgroups (container n i)) : ℝ) ≤ M) :
    (Nat.card (SolubleSubgroups n) : ℝ) ≤
      ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) * M := by
  have hcode : (Nat.card (SolubleSubgroups n) : ℝ) ≤
      (Nat.card (Σ i : LabelledIndex n, SameOrbitSubgroups (container n i)) : ℝ) := by
    exact_mod_cast card_soluble_le_same_orbit_sigma n
  have hindex : (Nat.card (LabelledIndex n) : ℝ) ≤
      ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) := by
    exact_mod_cast LabelledOrbitFamilyCount.card_index_le n
  calc
    (Nat.card (SolubleSubgroups n) : ℝ) ≤
        (Nat.card (Σ i : LabelledIndex n, SameOrbitSubgroups (container n i)) : ℝ) := hcode
    _ ≤ (Nat.card (LabelledIndex n) : ℝ) * M :=
      card_sigma_real_le_const (LabelledIndex n)
        (fun i => SameOrbitSubgroups (container n i)) M hlocal
    _ ≤ ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) * M :=
      mul_le_mul_of_nonneg_right hindex hM

/-- Absorb the actual counted-family overhead with the explicit coefficient 73.
The real offset a may be negative. -/
theorem count_of_per_container_positive (n : ℕ) (hn : 1 ≤ n) (a : ℝ)
    (hlocal : ∀ i : LabelledIndex n,
      (Nat.card (SameOrbitSubgroups (container n i)) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a)) :
    (Nat.card (SolubleSubgroups n) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a + 73 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
  have hraw : (Nat.card (SolubleSubgroups n) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a +
        2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 65 * (n : ℝ)) := by
    calc
      (Nat.card (SolubleSubgroups n) : ℝ) ≤
          ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) *
            (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a) :=
        card_soluble_le_index_mul n _ (by positivity) hlocal
      _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 65 * (n : ℝ)) *
            (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a) :=
        mul_le_mul_of_nonneg_right
          (ElementaryContainerOverhead.labelled_overhead_le_two_rpow n hn) (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a +
          2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 65 * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        congr 1
        ring
  exact BoundedOrbitExponent.absorb_container_overhead
    (Nat.card (SolubleSubgroups n)) n hn a (Real.logb 2 (n : ℝ))
    (ElementaryContainerOverhead.logb_two_le_four_sqrt n) hraw

/-- The exact short-orbit premise in the catalog H2 target. -/
def SmallOrbitBound (C : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
    (∀ i : Fin n, Nat.card (MulAction.orbit D i) < C) →
    (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)

/-- This contains the remaining per-container input, restricted to the actual
same-orbit subgroup family. Only positive total degrees need this input. -/
def PerContainerTransfer (C : ℕ) : Prop :=
  ∀ g : ℕ → ℝ, Monotone g → SmallOrbitBound C g →
    ∀ n : ℕ, 1 ≤ n → ∀ i : LabelledIndex n,
      (Nat.card (SameOrbitSubgroups (container n i)) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)

/-- Every subgroup of the permutation group on the empty set is the same group. -/
theorem subgroup_fin_zero_eq_top (D : Subgroup (Equiv.Perm (Fin 0))) : D = ⊤ := by
  apply le_antisymm le_top
  intro g _
  have hg : g = 1 := by
    apply Equiv.ext
    intro x
    exact Fin.elim0 x
  rw [hg]
  exact D.one_mem

theorem card_soluble_zero_le_one : Nat.card (SolubleSubgroups 0) ≤ 1 := by
  let code : SolubleSubgroups 0 → PUnit := fun _ => PUnit.unit
  have hcode : Function.Injective code := by
    intro D E _
    apply Subtype.ext
    exact (subgroup_fin_zero_eq_top D.1).trans (subgroup_fin_zero_eq_top E.1).symm
  simpa using Nat.card_le_card_of_injective code hcode

/-- The local premise itself forces the required bound at zero. In particular
no unsupported condition 0 ≤ g 0 is introduced. -/
theorem one_le_two_rpow_zero_of_small (C : ℕ) (g : ℕ → ℝ)
    (hsmall : SmallOrbitBound C g) : (1 : ℝ) ≤ (2 : ℝ) ^ g 0 := by
  let D : Subgroup (Equiv.Perm (Fin 0)) := ⊥
  have hsol : Group.IsSolvable D := by
    apply Group.isSolvable_of_comm
    intro a b
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact Fin.elim0 x
  have hlocal : (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ g 0 := by
    simpa using hsmall 0 D hsol (fun x => Fin.elim0 x)
  have hpos : 0 < Nat.card (Subgroup D) := by
    letI : Fintype (Subgroup D) := Fintype.ofFinite _
    have h : 0 < Fintype.card (Subgroup D) := Fintype.card_pos_iff.mpr ⟨⊥⟩
    simpa only [Nat.card_eq_fintype_card] using h
  have hone : (1 : ℝ) ≤ (Nat.card (Subgroup D) : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.card (Subgroup D) by omega)
  exact hone.trans hlocal

theorem count_zero_of_small (C : ℕ) (g : ℕ → ℝ)
    (hsmall : SmallOrbitBound C g) :
    (Nat.card (SolubleSubgroups 0) : ℝ) ≤ (2 : ℝ) ^ g 0 := by
  have hcard : (Nat.card (SolubleSubgroups 0) : ℝ) ≤ 1 := by
    exact_mod_cast card_soluble_zero_le_one
  exact hcard.trans (one_le_two_rpow_zero_of_small C g hsmall)

/-- Global transfer conditional on the exact same-orbit per-container input. -/
theorem transfer_with_constant_73 (C : ℕ) (hper : PerContainerTransfer C) :
    ∀ g : ℕ → ℝ, Monotone g → SmallOrbitBound C g →
      ∀ n : ℕ, (Nat.card (SolubleSubgroups n) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + 73 * n * Real.sqrt n) := by
  intro g hg hsmall n
  by_cases hn : n = 0
  · subst n
    simpa using count_zero_of_small C g hsmall
  · have hnpos : 1 ≤ n := by omega
    exact count_of_per_container_positive n hnpos (g n) (hper g hg hsmall n hnpos)

/-- The full catalog H2-shaped conclusion, with the remaining input explicit.
This is not an unconditional proof or an OMA.solution declaration. -/
theorem conditional_target_H2 (C : ℕ) (hper : PerContainerTransfer C) :
    ∃ (C : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g : ℕ → ℝ, Monotone g →
      (∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
        (∀ i : Fin n, Nat.card (MulAction.orbit D i) < C) →
        (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
      ∀ n : ℕ,
        (Nat.card {A : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable A} : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + K * n * Real.sqrt n) := by
  refine ⟨C, 73, by norm_num, ?_⟩
  intro g hg hsmall
  exact transfer_with_constant_73 C hper g hg hsmall

end GlobalSolubleCountTransfer
