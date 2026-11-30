import Mathlib

/-!
# Finite parity pairing for the A086811 research attempt

Status: uncompiled research draft. No Lean executable or Mathlib cache was available
to the author of this draft. These generic lemmas do not establish the A086811
integrality assertion, and do not address its nonnegativity assertion.

The caller must supply the finite pairing, the parity of paired weights, and the
coefficient congruence. The useful specialization has `f d = w d * c d`, with
`w d = M / d` and `c d` an integer cyclotomic coefficient sum.
-/

open scoped BigOperators

namespace OMA.Research.A086811

/-- Algebra behind the proposed truncated cyclotomic identity. In any commutative
semiring, if `Q` and `U` are inverses of `P`, and `V` is an inverse of `Q`, then
the two coefficient-pair representatives `P + U` and `Q + V` agree.

Applying this to a polynomial quotient still requires proving the three product
identities in that quotient and extracting the desired coefficient equality. -/
theorem reciprocal_pair_sum_eq {R : Type*} [CommSemiring R]
    (P Q U V : R) (hPQ : P * Q = 1) (hPU : P * U = 1)
    (hQV : Q * V = 1) : P + U = Q + V := by
  have hQU : Q = U := by
    calc
      Q = Q * (P * U) := by rw [hPU]; simp
      _ = (P * Q) * U := by ring
      _ = U := by rw [hPQ]; simp
  have hPV : P = V := by
    calc
      P = P * (Q * V) := by rw [hQV]; simp
      _ = (P * Q) * V := by ring
      _ = V := by rw [hPQ]; simp
  rw [hQU, hPV]
  exact add_comm _ _

/-- A finite sum of integers divisible by two is divisible by two. -/
theorem two_dvd_finset_sum {α : Type*} (s : Finset α) (f : α → ℤ)
    (h : ∀ a ∈ s, (2 : ℤ) ∣ f a) :
    (2 : ℤ) ∣ ∑ a ∈ s, f a := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp
  | @insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact dvd_add (h a (Finset.mem_insert_self a s))
        (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

/-- If weights sum to an even number and coefficients agree modulo two, the
weighted pair contributes an even integer. Exact coefficient equality is sufficient. -/
theorem two_dvd_weighted_pair (w₁ w₂ c₁ c₂ : ℤ)
    (hw : (2 : ℤ) ∣ w₁ + w₂) (hc : (2 : ℤ) ∣ c₂ - c₁) :
    (2 : ℤ) ∣ w₁ * c₁ + w₂ * c₂ := by
  obtain ⟨u, hu⟩ := hw
  obtain ⟨v, hv⟩ := hc
  refine ⟨u * c₁ + w₂ * v, ?_⟩
  calc
    w₁ * c₁ + w₂ * c₂ = (w₁ + w₂) * c₁ + w₂ * (c₂ - c₁) := by ring
    _ = (2 * u) * c₁ + w₂ * (2 * v) := by rw [hu, hv]
    _ = 2 * (u * c₁ + w₂ * v) := by ring

/-- A sum over disjoint paired finite sets is even when each pair sums to an
even integer. `reps` contains one representative of each pair. -/
theorem two_dvd_paired_sum {α : Type*} [DecidableEq α]
    (reps : Finset α) (τ : α → α) (f : α → ℤ)
    (hinj : ∀ a ∈ reps, ∀ b ∈ reps, τ a = τ b → a = b)
    (hdisjoint : Disjoint reps (reps.image τ))
    (hpair : ∀ a ∈ reps, (2 : ℤ) ∣ f a + f (τ a)) :
    (2 : ℤ) ∣ ∑ a ∈ reps ∪ reps.image τ, f a := by
  have himage :
      (∑ a ∈ reps.image τ, f a) = ∑ a ∈ reps, f (τ a) := by
    apply Finset.sum_image
    exact hinj
  rw [Finset.sum_union hdisjoint, himage, ← Finset.sum_add_distrib]
  exact two_dvd_finset_sum reps (fun a => f a + f (τ a)) hpair

/-- Algebraic endpoint of the proposed divisor argument.

The unpaired remainder has even weights. All other indices are partitioned into
disjoint pairs. Each pair has weights with even sum and coefficients congruent
modulo two. The entire weighted sum is therefore even.

This is a conditional finite-sum theorem. In the A086811 application, the divisor
partition and cyclotomic coefficient congruence remain separate obligations. -/
theorem two_dvd_weighted_sum_of_pairing {α : Type*} [DecidableEq α]
    (s rest reps : Finset α) (τ : α → α) (w c : α → ℤ)
    (hcover : s = rest ∪ (reps ∪ reps.image τ))
    (hrest_disjoint : Disjoint rest (reps ∪ reps.image τ))
    (hinj : ∀ a ∈ reps, ∀ b ∈ reps, τ a = τ b → a = b)
    (hpair_disjoint : Disjoint reps (reps.image τ))
    (heven : ∀ a ∈ rest, (2 : ℤ) ∣ w a)
    (hweights : ∀ a ∈ reps, (2 : ℤ) ∣ w a + w (τ a))
    (hcoeffs : ∀ a ∈ reps, (2 : ℤ) ∣ c (τ a) - c a) :
    (2 : ℤ) ∣ ∑ a ∈ s, w a * c a := by
  have hleft : (2 : ℤ) ∣ ∑ a ∈ rest, w a * c a := by
    apply two_dvd_finset_sum
    intro a ha
    obtain ⟨k, hk⟩ := heven a ha
    refine ⟨k * c a, ?_⟩
    rw [hk]
    ring
  have hright : (2 : ℤ) ∣ ∑ a ∈ reps ∪ reps.image τ, w a * c a := by
    apply two_dvd_paired_sum reps τ (fun a => w a * c a) hinj hpair_disjoint
    intro a ha
    exact two_dvd_weighted_pair (w a) (w (τ a)) (c a) (c (τ a))
      (hweights a ha) (hcoeffs a ha)
  rw [hcover, Finset.sum_union hrest_disjoint]
  exact dvd_add hleft hright

/-- Once twice a rational is an even integer, that rational is an integer. -/
theorem exists_int_of_two_mul_eq_even {b : ℚ} {N : ℤ}
    (hb : 2 * b = (N : ℚ)) (hN : (2 : ℤ) ∣ N) :
    ∃ z : ℤ, b = (z : ℚ) := by
  obtain ⟨z, hz⟩ := hN
  refine ⟨z, ?_⟩
  rw [hz] at hb
  push_cast at hb
  linarith

end OMA.Research.A086811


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


#print axioms _root_.OMA.Research.A086811.reciprocal_pair_sum_eq
#print axioms _root_.OMA.Research.A086811.Guards.reciprocal_pair_sum_eq
#print axioms _root_.OMA.Research.A086811.two_dvd_finset_sum
#print axioms _root_.OMA.Research.A086811.Guards.two_dvd_finset_sum
#print axioms _root_.OMA.Research.A086811.two_dvd_weighted_pair
#print axioms _root_.OMA.Research.A086811.Guards.two_dvd_weighted_pair
#print axioms _root_.OMA.Research.A086811.two_dvd_paired_sum
#print axioms _root_.OMA.Research.A086811.Guards.two_dvd_paired_sum
#print axioms _root_.OMA.Research.A086811.two_dvd_weighted_sum_of_pairing
#print axioms _root_.OMA.Research.A086811.Guards.two_dvd_weighted_sum_of_pairing
#print axioms _root_.OMA.Research.A086811.exists_int_of_two_mul_eq_even
#print axioms _root_.OMA.Research.A086811.Guards.exists_int_of_two_mul_eq_even
