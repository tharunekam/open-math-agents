import OMAReductions.R_Erdos853_erdos_853_parts_i_R1

namespace Erdos853Certificate

open Filter

lemma missing_even_nonempty (g : ℕ → ℕ) (x : ℕ) :
    {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ (∃ n ≤ x, g n = t)}.Nonempty := by
  let M := (Finset.range (x + 1)).sup g
  refine ⟨2 * (M + 1), by omega, by omega, ?_⟩
  rintro ⟨n, hn, he⟩
  have hle : g n ≤ M :=
    Finset.le_sup (Finset.mem_range.mpr (by omega : n < x + 1))
  omega

lemma least_missing_even_tendsto (g : ℕ → ℕ)
    (occurs : ∀ t : ℕ, 0 < t → t % 2 = 0 → ∃ n : ℕ, g n = t) :
    Tendsto (fun x : ℕ =>
      sInf {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ (∃ n ≤ x, g n = t)}) atTop atTop := by
  classical
  have witnesses : ∀ t : ℕ, ∃ n : ℕ, 0 < t → t % 2 = 0 → g n = t := by
    intro t
    by_cases ht : 0 < t ∧ t % 2 = 0
    · obtain ⟨n, hn⟩ := occurs t ht.1 ht.2
      exact ⟨n, fun _ _ => hn⟩
    · refine ⟨0, ?_⟩
      intro hp he
      exact (ht ⟨hp, he⟩).elim
  choose f hf using witnesses
  apply tendsto_atTop_atTop.mpr
  intro b
  let X := (Finset.range b).sup f
  refine ⟨X, ?_⟩
  intro x hx
  let m := sInf {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ (∃ n ≤ x, g n = t)}
  change b ≤ m
  by_contra! hm
  have hmprop : 0 < m ∧ m % 2 = 0 ∧ ¬ (∃ n ≤ x, g n = m) :=
    Nat.sInf_mem (missing_even_nonempty g x)
  have hbound : f m ≤ X := Finset.le_sup (Finset.mem_range.mpr hm)
  exact hmprop.2.2 ⟨f m, hbound.trans hx, hf m hmprop.1 hmprop.2.1⟩

end Erdos853Certificate
