import OMAReductions.R_oeis_a000009_R10_H1_R1

/- Research draft only: not compiled, not a submission. The final analytic
input (Gordon–Ono density theorem) is not supplied by this file. -/
namespace Research.A000009

open OMA.S_oeis_a000009
open Finset
open scoped BigOperators Classical

/-- Inject each subset of [1,m] into a partition of n by adding a fresh large part. -/
theorem elementary_growth (m n : ℕ) (hn : m*m+m < n) :
    2^m ≤ strictPartitionCount n := by
  classical
  rw [OMA.R_oeis_a000009_R10.strictPartitionCount_eq_subsetCount]
  let f (T : Finset ℕ) := insert (n - ∑ x ∈ T, x) T
  have bound (T : Finset ℕ) (hT : T ∈ (Icc 1 m).powerset) :
      (∑ x ∈ T, x) ≤ m*m := by
    have hsub := mem_powerset.mp hT
    have hc : T.card ≤ m := by
      simpa using card_le_card hsub
    calc
      _ ≤ ∑ _x ∈ T, m := sum_le_sum fun x hx => (mem_Icc.mp (hsub hx)).2
      _ = T.card*m := by simp
      _ ≤ _ := Nat.mul_le_mul_right m hc
  have large (T : Finset ℕ) (hT : T ∈ (Icc 1 m).powerset) :
      m < n - ∑ x ∈ T, x := by
    have hb := bound T hT
    omega
  have recover (T : Finset ℕ) (hT : T ∈ (Icc 1 m).powerset) :
      (f T).filter (fun x => x ≤ m) = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hxm⟩ := mem_filter.mp hx
      rcases mem_insert.mp hx with h | h
      · have hl := large T hT
        omega
      · exact h
    · intro hx
      exact mem_filter.mpr ⟨mem_insert_of_mem hx,(mem_Icc.mp (mem_powerset.mp hT hx)).2⟩
  have maps : Set.MapsTo f (↑((Icc 1 m).powerset) : Set (Finset ℕ))
      (↑((Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)) : Set (Finset ℕ)) := by
    intro T hT
    change T ∈ (Icc 1 m).powerset at hT
    have hl := large T hT
    have hsub := mem_powerset.mp hT
    have hb := bound T hT
    have hnot : n - ∑ x ∈ T, x ∉ T := by
      intro hx
      have h := (mem_Icc.mp (hsub hx)).2
      omega
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro x hx
      rcases mem_insert.mp hx with h | h
      · subst x
        exact mem_Icc.mpr ⟨by omega, Nat.sub_le ..⟩
      · obtain ⟨hp, hm⟩ := mem_Icc.mp (hsub h)
        exact mem_Icc.mpr ⟨hp,by omega⟩
    · change (∑ x ∈ insert (n - ∑ y ∈ T, y) T, x) = n
      rw [sum_insert hnot]
      omega
  have inj : (↑((Icc 1 m).powerset) : Set (Finset ℕ)).InjOn f := by
    intro T hT U hU he
    change T ∈ (Icc 1 m).powerset at hT
    change U ∈ (Icc 1 m).powerset at hU
    rw [← recover T hT, ← recover U hU, he]
  simpa [card_powerset] using card_le_card_of_injOn f maps inj

/-- Finite combinatorial consequence of the uniform supply claim. The numerical
constant is deliberately loose. It avoids needing partition asymptotics. -/
theorem many_exceptions (start t : ℕ) (ht : 1 ≤ t)
    (hstart : start ≤ 2^(32*t))
    (hq45 : strictPartitionCount 45 = 2048)
    (supply : ∀ x, start ≤ x → ∃ A : Finset ℕ, x.log2 / 32 < A.card ∧
      ∀ a ∈ A, (∃ m, 0 < m ∧ a = strictPartitionCount m) ∧
        x ≤ a ∧ 2*a ≤ 3*x ∧
        ∀ s, 1000 ≤ s → (∃ m, 0 < m ∧ s = strictPartitionCount m) →
          s*s ≤ x → ¬ s ∣ a) :
    t*t ≤ ((range ((64*t+1)^2)).filter
      (fun i => ¬ 2048 ∣ strictPartitionCount i)).card := by
  classical
  let N := (64*t+1)^2
  let E := (range N).filter (fun i => ¬ 2048 ∣ strictPartitionCount i)
  let J := Ico t (2*t)
  let B (j : ℕ) := E.filter (fun i =>
    2^(32*j) ≤ strictPartitionCount i ∧ 2*strictPartitionCount i ≤ 3*2^(32*j))
  have cardB (j : ℕ) (hj : j ∈ J) : t ≤ (B j).card := by
    obtain ⟨hjlo,hjhi⟩ := mem_Ico.mp hj
    let x := (2 : ℕ)^(32*j)
    have hx : start ≤ x := hstart.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨A,hA,good⟩ := supply x hx
    have hlog : x.log2 / 32 = j := by
      dsimp [x]
      rw [Nat.log2_eq_log_two, Nat.log_pow (by decide)]
      omega
    have hsmall : 2048*2048 ≤ x := by
      exact (by decide : 2048*2048 ≤ (2:ℕ)^32).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hsub : A ⊆ (B j).image strictPartitionCount := by
      intro a ha
      obtain ⟨⟨i,hi,hai⟩,hlo,hhi,hclean⟩ := good a ha
      have hn : i < N := by
        by_contra! h
        have hg : (64*t)*(64*t)+64*t < i := by
          dsimp [N] at h
          nlinarith
        have hbig := elementary_growth (64*t) i hg
        have hnext : (2:ℕ)^(32*j+1) ≤ 2^(64*t) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 0 < x := pow_pos (by decide) _
        have halt : a < (2:ℕ)^(32*j+1) := by
          rw [pow_succ]
          change a < x*2
          omega
        omega
      have hnd : ¬ 2048 ∣ strictPartitionCount i := by
        rw [← hai]
        exact hclean 2048 (by decide) ⟨45,by decide,hq45.symm⟩ hsmall
      apply mem_image.mpr
      refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hn,hnd⟩,?_⟩,hai.symm⟩
      exact ⟨hai ▸ hlo,hai ▸ hhi⟩
    have hcard := (card_le_card hsub).trans card_image_le
    rw [hlog] at hA
    omega
  have disj : (J : Set ℕ).PairwiseDisjoint B := by
    intro j hj k hk hne
    apply disjoint_left.mpr
    intro i hij hik
    obtain ⟨_,hjlo,hjhi⟩ := mem_filter.mp hij
    obtain ⟨_,hklo,hkhi⟩ := mem_filter.mp hik
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · have hp : (2:ℕ)^(32*j+1) ≤ 2^(32*k) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at hp
      have hpos : 0 < (2:ℕ)^(32*j) := pow_pos (by decide) _
      omega
    · have hp : (2:ℕ)^(32*k+1) ≤ 2^(32*j) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at hp
      have hpos : 0 < (2:ℕ)^(32*k) := pow_pos (by decide) _
      omega
  have sub : J.biUnion B ⊆ E := by
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hj).1
  have hJ : J.card = t := by simp [J]; omega
  change t*t ≤ E.card
  calc
    t*t = ∑ _j ∈ J, t := by simp [hJ]
    _ ≤ ∑ j ∈ J, (B j).card := sum_le_sum cardB
    _ = (J.biUnion B).card := (card_biUnion disj).symm
    _ ≤ E.card := card_le_card sub

end Research.A000009
