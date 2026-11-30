import Mathlib

/-!
Uniqueness of positive prime-power presentations for canonical degree indexing.
Complete source candidate; no Lean compilation or kernel acceptance is claimed.
-/

namespace PrimePowerPresentation

theorem prime_power_unique {p q d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hd : 0 < d) (he : 0 < e)
    (hpow : p ^ d = q ^ e) : p = q ∧ d = e := by
  have hpdiv : p ∣ p ^ d := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
    rw [hk, pow_succ]
    exact ⟨p ^ k, Nat.mul_comm _ _⟩
  have hpdivq : p ∣ q ^ e := by rw [← hpow]; exact hpdiv
  have hpq : p ∣ q := hp.dvd_of_dvd_pow hpdivq
  have hp_eq_q : p = q := ((Nat.dvd_prime hq).1 hpq).resolve_left hp.ne_one
  refine ⟨hp_eq_q, ?_⟩
  rw [← hp_eq_q] at hpow
  have hp_one : 1 < p := by have := hp.two_le; omega
  apply Nat.le_antisymm
  · exact (Nat.pow_le_pow_iff_right hp_one).1 hpow.le
  · exact (Nat.pow_le_pow_iff_right hp_one).1 hpow.symm.le

def Data := {pd : ℕ × ℕ // pd.1.Prime ∧ 0 < pd.2}

def degree (a : Data) : ℕ := a.1.1 ^ a.1.2

theorem degree_injective : Function.Injective degree := by
  intro a b h
  obtain ⟨hp, hd⟩ := prime_power_unique a.2.1 b.2.1 a.2.2 b.2.2 h
  exact Subtype.ext (Prod.ext hp hd)

theorem presentation_subsingleton (n : ℕ) : Subsingleton {a : Data // degree a = n} := by
  refine ⟨?_⟩
  intro a b
  apply Subtype.ext
  exact degree_injective (a.2.trans b.2.symm)

end PrimePowerPresentation
