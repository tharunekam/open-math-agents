import Mathlib

namespace MO503885

open Finset

/-- Split a tied mass level to obtain a weighted upper set containing exactly p. -/
theorem exists_weighted_quantile {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (hpos : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ (h : ℝ) (W : ι → ℝ), 0 < h ∧ (∀ i, 0 ≤ W i ∧ W i ≤ 1) ∧
      (∀ i, h < μ i → W i = 1) ∧ (∀ i, μ i < h → W i = 0) ∧
      ∑ i, W i * μ i = p := by
  classical
  let support := univ.filter (fun i ↦ 0 < μ i)
  have hs : support.Nonempty := by
    by_contra! he
    have hzero : ∀ i, μ i = 0 := by
      intro i
      by_contra hn
      have his : i ∈ support := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hpos i) (Ne.symm hn)⟩
      simp [he] at his
    simp [hzero] at hm
  let mass (t : ℝ) := ∑ i ∈ univ.filter (fun i ↦ t ≤ μ i), μ i
  let good := support.filter (fun i ↦ p ≤ mass (μ i))
  have hgood : good.Nonempty := by
    obtain ⟨i,hi,hmin⟩ := support.exists_min_image μ hs
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    have hfull : mass (μ i) = ∑ j, μ j := by
      apply Finset.sum_subset_zero_on_sdiff (filter_subset _ _) _ (fun _ _ ↦ rfl)
      intro j h
      have hji : ¬ μ i ≤ μ j := fun hc ↦ (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,hc⟩)
      apply le_antisymm _ (hpos _)
      by_contra! hposj
      exact hji (hmin j (mem_filter.mpr ⟨mem_univ _,hposj⟩))
    simpa [hfull,hm] using hp1
  obtain ⟨u,hu,humax⟩ := good.exists_max_image μ hgood
  let h := μ u
  have h0 : 0 < h := (mem_filter.mp (mem_filter.mp hu).1).2
  let A := univ.filter (fun i ↦ h < μ i)
  let B := univ.filter (fun i ↦ h = μ i)
  let a := ∑ i ∈ A, μ i
  let b := ∑ i ∈ B, μ i
  have ha : a ≤ p := by
    by_cases hn : A.Nonempty
    · obtain ⟨i,hi,hmn⟩ := A.exists_min_image μ hn
      have hh : univ.filter (fun j ↦ μ i ≤ μ j) = A := by
        ext j
        simp only [A,mem_filter,mem_univ,true_and]
        exact ⟨fun hx ↦ lt_of_lt_of_le (mem_filter.mp hi).2 hx,
          fun hx ↦ hmn j (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩
      have hnot : i ∉ good := fun hgi ↦ (mem_filter.mp hi).2.not_ge (humax i hgi)
      have hn' : ¬ p ≤ mass (μ i) := fun hc ↦ hnot (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h0.trans (mem_filter.mp hi).2⟩,hc⟩)
      rw [show mass (μ i)=a by simp [mass,a,hh]] at hn'
      exact le_of_lt (lt_of_not_ge hn')
    · simp [a,not_nonempty_iff_eq_empty.mp hn,hp.le]
  have hsplit : A ∪ B = univ.filter (fun i ↦ h ≤ μ i) := by
    ext i
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and]
    exact ⟨fun hx ↦ hx.elim le_of_lt le_of_eq, fun hx ↦ hx.lt_or_eq⟩
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_filter.mp hi).2.ne (mem_filter.mp hj).2
  have hb : 0 < b := by
    apply Finset.sum_pos' (fun i _ ↦ hpos i)
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩,h0⟩
  have hab : p ≤ a+b := by
    have hhu := (mem_filter.mp hu).2
    change p ≤ ∑ i ∈ univ.filter (fun j ↦ h ≤ μ j), μ i at hhu
    rwa [← hsplit,sum_union hdis] at hhu
  let t := (p-a)/b
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hb.le
  have ht' : t ≤ 1 := (div_le_one hb).mpr (by linarith)
  let W := fun i ↦ if i ∈ A then (1:ℝ) else if i ∈ B then t else 0
  refine ⟨h,W,h0,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i∈A <;> by_cases hj : i∈B <;> simp [W,hi,hj,ht,ht']
  · intro i hi
    simp [W,A,hi]
  · intro i hi
    simp [W,A,B,hi.not_gt,hi.ne']
  · have hsum (i : ι) : W i*μ i = (if i∈A then μ i else 0) +
        t*(if i∈B then μ i else 0) := by
      by_cases hi : i∈A
      · have hj := disjoint_left.mp hdis hi
        simp [W,hi,hj]
      · by_cases hj : i∈B <;> simp [W,hi,hj]
    simp_rw [hsum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    change a+t*b=p
    dsimp [t]
    field_simp
    ring

end MO503885
