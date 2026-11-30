/- Append this fragment directly after the unmodified w07 source file. -/

universe u

namespace OMA.Research.A086811.Guards

theorem reciprocal_pair_sum_eq {R : Type u} [CommSemiring R]
    (P Q U V : R) (hPQ : P * Q = 1) (hPU : P * U = 1)
    (hQV : Q * V = 1) : P + U = Q + V :=
  @_root_.OMA.Research.A086811.reciprocal_pair_sum_eq
    R _ P Q U V hPQ hPU hQV

theorem two_dvd_finset_sum {α : Type u} (s : Finset α) (f : α → ℤ)
    (h : ∀ a ∈ s, (2 : ℤ) ∣ f a) :
    (2 : ℤ) ∣ ∑ a ∈ s, f a :=
  @_root_.OMA.Research.A086811.two_dvd_finset_sum α s f h

theorem two_dvd_weighted_pair (w₁ w₂ c₁ c₂ : ℤ)
    (hw : (2 : ℤ) ∣ w₁ + w₂) (hc : (2 : ℤ) ∣ c₂ - c₁) :
    (2 : ℤ) ∣ w₁ * c₁ + w₂ * c₂ :=
  @_root_.OMA.Research.A086811.two_dvd_weighted_pair w₁ w₂ c₁ c₂ hw hc

theorem two_dvd_paired_sum {α : Type u} [DecidableEq α]
    (reps : Finset α) (τ : α → α) (f : α → ℤ)
    (hinj : ∀ a ∈ reps, ∀ b ∈ reps, τ a = τ b → a = b)
    (hdisjoint : Disjoint reps (reps.image τ))
    (hpair : ∀ a ∈ reps, (2 : ℤ) ∣ f a + f (τ a)) :
    (2 : ℤ) ∣ ∑ a ∈ reps ∪ reps.image τ, f a :=
  @_root_.OMA.Research.A086811.two_dvd_paired_sum
    α _ reps τ f hinj hdisjoint hpair

theorem two_dvd_weighted_sum_of_pairing {α : Type u} [DecidableEq α]
    (s rest reps : Finset α) (τ : α → α) (w c : α → ℤ)
    (hcover : s = rest ∪ (reps ∪ reps.image τ))
    (hrest_disjoint : Disjoint rest (reps ∪ reps.image τ))
    (hinj : ∀ a ∈ reps, ∀ b ∈ reps, τ a = τ b → a = b)
    (hpair_disjoint : Disjoint reps (reps.image τ))
    (heven : ∀ a ∈ rest, (2 : ℤ) ∣ w a)
    (hweights : ∀ a ∈ reps, (2 : ℤ) ∣ w a + w (τ a))
    (hcoeffs : ∀ a ∈ reps, (2 : ℤ) ∣ c (τ a) - c a) :
    (2 : ℤ) ∣ ∑ a ∈ s, w a * c a :=
  @_root_.OMA.Research.A086811.two_dvd_weighted_sum_of_pairing
    α _ s rest reps τ w c hcover hrest_disjoint hinj hpair_disjoint
    heven hweights hcoeffs

theorem exists_int_of_two_mul_eq_even {b : ℚ} {N : ℤ}
    (hb : 2 * b = (N : ℚ)) (hN : (2 : ℤ) ∣ N) :
    ∃ z : ℤ, b = (z : ℚ) :=
  @_root_.OMA.Research.A086811.exists_int_of_two_mul_eq_even b N hb hN

end OMA.Research.A086811.Guards
