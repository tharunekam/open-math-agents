import Mathlib

/- Standalone generic rational integrality assembly.
   Existing component bodies are preserved byte for byte after removing
   only their first import line. See ASSEMBLY.json for exact provenance. -/

/- BEGIN EXACT BODY: components/NumeratorParity.lean -/

/-!
# Generic cyclotomic numerator parity: reproducible helper assembly

Pinned Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474 (Lean v4.33.1).

This standalone source contains exact helper bodies followed by a new
integration proof. ASSEMBLY.json binds the original files and embedded byte
ranges. Each original import header is replaced by the single header above.
Historical status comments inside components describe their creation time.
The current assembly is a candidate pending its own hosted compiler check.

The conclusion concerns a general integer numerator. No primorial
specialization, rational normalization, or nonnegativity assertion is made.
-/

/- BEGIN component ParityPairing.lean; source SHA-256 d3b204b9b6fe8c2dc2cc8b9c8ccea470d82c4c7bae80817f85807fbdce956442 -/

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
/- END component ParityPairing.lean -/

/- BEGIN component TruncatedCyclotomicPair.lean; source SHA-256 b29476ade4d3f05fb58bfce3676a2baf7c83e86b57f79d90efc262f26a5efd54 -/

/-!
# Finite coefficient agreement for the A086811 parity pairing

Research support for `tharunekam/open-math-agents` only.

Pinned dependency: Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
with Lean `v4.33.1`.

This module supplies the polynomial bridge missing from the w07 checkpoint at
`24dfbc2c6ccd0b981e1ac29f03575915a5fe4991`. It works directly with agreement
of coefficients in degrees `0, ..., n`, without constructing a quotient ring.
The inverse argument uses explicit product relations, so it applies even when
the coefficient ring has zero divisors.

The final theorem proves equality of paired cyclotomic coefficient sums under
explicit divisibility and prime hypotheses. It does not construct the divisor
pairing, normalize the rational A086811 sum, or prove its sign.

Status at creation: source reviewed against the pinned public Mathlib APIs;
not yet compiled. A real compiler run and its declaration audits are required.
-/

open Polynomial

namespace OMA.Research.A086811.Truncated

/-- The two polynomials have equal coefficients in every degree at most `n`. -/
def CoeffEqThrough {R : Type*} [Semiring R] (n : ℕ) (f g : R[X]) : Prop :=
  ∀ k : ℕ, k ≤ n → f.coeff k = g.coeff k

namespace CoeffEqThrough

section Semiring

variable {R : Type*} [Semiring R] {n m : ℕ}
variable {f g h f' g' : R[X]}

theorem refl (n : ℕ) (f : R[X]) : CoeffEqThrough n f f :=
  fun _ _ => rfl

theorem of_eq (hfg : f = g) : CoeffEqThrough n f g :=
  fun k _ => congrArg (fun p : R[X] => p.coeff k) hfg

theorem symm (hfg : CoeffEqThrough n f g) : CoeffEqThrough n g f :=
  fun k hk => (hfg k hk).symm

theorem trans (hfg : CoeffEqThrough n f g) (hgh : CoeffEqThrough n g h) :
    CoeffEqThrough n f h :=
  fun k hk => (hfg k hk).trans (hgh k hk)

theorem mono (hfg : CoeffEqThrough n f g) (hmn : m ≤ n) :
    CoeffEqThrough m f g :=
  fun k hk => hfg k (Nat.le_trans hk hmn)

theorem add (hff' : CoeffEqThrough n f f') (hgg' : CoeffEqThrough n g g') :
    CoeffEqThrough n (f + g) (f' + g') := by
  intro k hk
  simp only [Polynomial.coeff_add]
  rw [hff' k hk, hgg' k hk]

/-- Multiplication preserves finite coefficient agreement. Only indices at
most `k` occur in the antidiagonal formula for the coefficient of degree `k`. -/
theorem mul (hff' : CoeffEqThrough n f f') (hgg' : CoeffEqThrough n g g') :
    CoeffEqThrough n (f * g) (f' * g') := by
  intro k hk
  simp only [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hi : ij.1 ≤ n := by omega
  have hj : ij.2 ≤ n := by omega
  rw [hff' ij.1 hi, hgg' ij.2 hj]

/-- A left inverse and a right inverse agree through the specified degree.
No cancellation property or nonzero-divisor hypothesis is used. -/
theorem inverse_unique {a b c : R[X]}
    (hba : CoeffEqThrough n (b * a) 1)
    (hac : CoeffEqThrough n (a * c) 1) :
    CoeffEqThrough n b c := by
  have hb : CoeffEqThrough n (b * (a * c)) b := by
    simpa only [mul_one] using mul (refl n b) hac
  have hc : CoeffEqThrough n ((b * a) * c) c := by
    simpa only [one_mul] using mul hba (refl n c)
  exact trans (symm hb) (by simpa only [mul_assoc] using hc)

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The three product relations used by the even-index cyclotomic pairing
imply agreement of the paired sums in every degree through `n`. -/
theorem reciprocal_pair_sum {a b c d : R[X]}
    (hab : CoeffEqThrough n (a * b) 1)
    (hac : CoeffEqThrough n (a * c) 1)
    (hbd : CoeffEqThrough n (b * d) 1) :
    CoeffEqThrough n (a + c) (b + d) := by
  have hba : CoeffEqThrough n (b * a) 1 := by
    simpa only [mul_comm a b] using hab
  have hbc : CoeffEqThrough n b c := inverse_unique hba hac
  have had : CoeffEqThrough n a d := inverse_unique hab hbd
  intro k hk
  simp only [Polynomial.coeff_add]
  rw [had k hk, ← hbc k hk]
  exact add_comm _ _

end CommSemiring

end CoeffEqThrough

section Expansion

variable {R : Type*} [CommSemiring R] {n p m : ℕ} {f : R[X]}

/-- If the constant coefficient is one and all positive coefficients below
`m` vanish, expansion by `p` is one through every degree below `m * p`. -/
theorem expand_coeffEqThrough_one_of_gap (hp : 0 < p)
    (hzero : f.coeff 0 = 1)
    (hgap : ∀ k : ℕ, 0 < k → k < m → f.coeff k = 0)
    (hn : n < m * p) :
    CoeffEqThrough n (Polynomial.expand R p f) 1 := by
  intro k hk
  by_cases hkzero : k = 0
  · subst k
    simp [Polynomial.coeff_expand hp, hzero]
  · by_cases hpk : p ∣ k
    · obtain ⟨j, rfl⟩ := hpk
      have hjpos : 0 < j := by
        apply Nat.pos_of_ne_zero
        intro hjzero
        apply hkzero
        simp [hjzero]
      have hjlt : j < m := by
        by_contra hj
        have hle : p * m ≤ p * j :=
          Nat.mul_le_mul_left p (Nat.le_of_not_gt hj)
        have hlt : p * j < p * m := by
          calc
            p * j ≤ n := hk
            _ < m * p := hn
            _ = p * m := Nat.mul_comm m p
        exact (not_lt_of_ge hle) hlt
      rw [Polynomial.coeff_expand_mul' hp, hgap j hjpos hjlt,
        Polynomial.coeff_one, if_neg hkzero]
    · rw [Polynomial.coeff_expand hp, if_neg hpk,
        Polynomial.coeff_one, if_neg hkzero]

/-- The case of a unit constant coefficient and an expansion factor larger
than the degree cutoff. -/
theorem expand_coeffEqThrough_one (hp : 0 < p)
    (hzero : f.coeff 0 = 1) (hn : n < p) :
    CoeffEqThrough n (Polynomial.expand R p f) 1 := by
  apply expand_coeffEqThrough_one_of_gap (m := 1) hp hzero
  · intro k hkpos hklt
    omega
  · simpa only [one_mul] using hn

/-- For `n < 2 * p`, only the constant and linear coefficients matter. -/
theorem expand_coeffEqThrough_one_of_linear_zero (hp : 0 < p)
    (hzero : f.coeff 0 = 1) (hone : f.coeff 1 = 0) (hn : n < 2 * p) :
    CoeffEqThrough n (Polynomial.expand R p f) 1 := by
  apply expand_coeffEqThrough_one_of_gap (m := 2) hp hzero
  · intro k hkpos hklt
    have hkone : k = 1 := by omega
    simpa only [hkone] using hone
  · exact hn

end Expansion

section Cyclotomic

variable {R : Type*} [CommRing R]

/-- A cyclotomic polynomial whose index is divisible by four has zero linear
coefficient. This includes index zero, where the polynomial is one. -/
theorem cyclotomic_coeff_one_eq_zero_of_four_dvd {d : ℕ} (hd : 4 ∣ d) :
    (Polynomial.cyclotomic d R).coeff 1 = 0 := by
  obtain ⟨k, rfl⟩ := hd
  have hindex : 4 * k = (2 * k) * 2 := by omega
  have htwo : 2 ∣ 2 * k := ⟨k, rfl⟩
  rw [hindex, ← Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two htwo R,
    Polynomial.coeff_expand (by decide : 0 < (2 : ℕ)),
    if_neg (by decide : ¬ (2 : ℕ) ∣ 1)]

/-- The polynomial bridge for the even-index pairing. The three truncated
product identities follow from the prime cyclotomic expansion identities.

The caller supplies only the arithmetic hypotheses for the divisor pair;
the coefficient identities are proved here. -/
theorem cyclotomic_pair_coeffEqThrough {n d ell q : ℕ}
    (hd : 1 < d) (hfour : 4 ∣ d)
    (hell : Nat.Prime ell) (hq : Nat.Prime q)
    (helld : ¬ ell ∣ d) (hqdell : ¬ q ∣ d * ell)
    (hnell : n < 2 * ell) (hnq : n < q) :
    CoeffEqThrough n
      (Polynomial.cyclotomic d R + Polynomial.cyclotomic (d * q) R)
      (Polynomial.cyclotomic (d * ell) R + Polynomial.cyclotomic (d * ell * q) R) := by
  have hqd : ¬ q ∣ d := by
    intro hqd
    exact hqdell (dvd_mul_of_dvd_left hqd ell)
  have hdell : 1 < d * ell := by
    calc
      1 < d := hd
      _ ≤ d * ell := by
        simpa only [mul_one] using Nat.mul_le_mul_left d hell.one_lt.le
  have hzero : (Polynomial.cyclotomic d R).coeff 0 = 1 :=
    Polynomial.cyclotomic_coeff_zero R hd
  have hone : (Polynomial.cyclotomic d R).coeff 1 = 0 :=
    cyclotomic_coeff_one_eq_zero_of_four_dvd hfour
  have hab : CoeffEqThrough n
      (Polynomial.cyclotomic d R * Polynomial.cyclotomic (d * ell) R) 1 := by
    rw [mul_comm (Polynomial.cyclotomic d R),
      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hell helld R]
    exact expand_coeffEqThrough_one_of_linear_zero hell.pos hzero hone hnell
  have hac : CoeffEqThrough n
      (Polynomial.cyclotomic d R * Polynomial.cyclotomic (d * q) R) 1 := by
    rw [mul_comm (Polynomial.cyclotomic d R),
      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq hqd R]
    exact expand_coeffEqThrough_one hq.pos hzero hnq
  have hbd : CoeffEqThrough n
      (Polynomial.cyclotomic (d * ell) R *
        Polynomial.cyclotomic (d * ell * q) R) 1 := by
    rw [mul_comm (Polynomial.cyclotomic (d * ell) R),
      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq hqdell R]
    exact expand_coeffEqThrough_one hq.pos
      (Polynomial.cyclotomic_coeff_zero R hdell) hnq
  exact CoeffEqThrough.reciprocal_pair_sum hab hac hbd

/-- The exact degree-`n` integer coefficient equality needed by the weighted
parity pairing is the specialization `R := ℤ` of this theorem. -/
theorem cyclotomic_pair_coeff_eq {n d ell q : ℕ}
    (hd : 1 < d) (hfour : 4 ∣ d)
    (hell : Nat.Prime ell) (hq : Nat.Prime q)
    (helld : ¬ ell ∣ d) (hqdell : ¬ q ∣ d * ell)
    (hnell : n < 2 * ell) (hnq : n < q) :
    (Polynomial.cyclotomic d R).coeff n + (Polynomial.cyclotomic (d * q) R).coeff n =
      (Polynomial.cyclotomic (d * ell) R).coeff n +
        (Polynomial.cyclotomic (d * ell * q) R).coeff n := by
  have h := cyclotomic_pair_coeffEqThrough (R := R)
    hd hfour hell hq helld hqdell hnell hnq
  simpa only [Polynomial.coeff_add] using h n (Nat.le_refl n)

end Cyclotomic

end OMA.Research.A086811.Truncated
/- END component TruncatedCyclotomicPair.lean -/

/- BEGIN component DivisorPairing.lean; source SHA-256 73033d7932b0e57a21f5c098668b5f42f412087b5a863428511b36f7883780a2 -/

/-!
# An actual finite divisor pairing for the A086811 parity argument

Complementary arithmetic support for `tharunekam/open-math-agents`.
Pinned Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474` (Lean v4.33.1).

For a positive integer `M` and an odd prime `ell` dividing `M` exactly once,
the divisors with odd quotient weight `M / d` split into disjoint pairs
`d, d * ell`, represented by divisors not divisible by `ell`.
The other divisors have even quotient weight.

This module constructs that partition and proves the actual arithmetic and
finite-set hypotheses needed by the existing `ParityPairing.lean` helper.
The final theorem does not assume a partition or a paired-weight identity.

Status at creation: candidate source, not yet compiled. Existing first-batch
coefficient and parity-helper source files are unchanged.
-/

namespace OMA.Research.A086811.DivisorPairing

/-- Divisors whose natural quotient weight is even. -/
def evenWeightDivisors (M : ℕ) : Finset ℕ :=
  M.divisors.filter fun d => Even (M / d)

/-- Representatives of the odd-weight pairs: omit the pairing prime. -/
def oddWeightRepresentatives (M ell : ℕ) : Finset ℕ :=
  M.divisors.filter fun d => Odd (M / d) ∧ ¬ ell ∣ d

/-- The exact natural quotient, then cast to the integers. -/
def quotientWeight (M d : ℕ) : ℤ := ((M / d : ℕ) : ℤ)

@[simp]
theorem mem_evenWeightDivisors {M d : ℕ} :
    d ∈ evenWeightDivisors M ↔ d ∈ M.divisors ∧ Even (M / d) := by
  simp only [evenWeightDivisors, Finset.mem_filter]

@[simp]
theorem mem_oddWeightRepresentatives {M ell d : ℕ} :
    d ∈ oddWeightRepresentatives M ell ↔
      d ∈ M.divisors ∧ Odd (M / d) ∧ ¬ ell ∣ d := by
  simp only [oddWeightRepresentatives, Finset.mem_filter]

/-- If a divisor omits a prime of `M`, adjoining that prime still gives a
divisor. Euclid's lemma puts the prime in the complementary quotient. -/
theorem mul_prime_dvd_of_dvd_of_not_dvd {M ell d : ℕ}
    (hell : Nat.Prime ell) (hellM : ell ∣ M)
    (hd : d ∣ M) (helld : ¬ ell ∣ d) : d * ell ∣ M := by
  have hprod : ell ∣ d * (M / d) := by
    simpa only [Nat.mul_div_cancel' hd] using hellM
  have hquot : ell ∣ M / d := (hell.dvd_mul.mp hprod).resolve_left helld
  obtain ⟨k, hk⟩ := hquot
  refine ⟨k, ?_⟩
  calc
    M = d * (M / d) := (Nat.mul_div_cancel' hd).symm
    _ = d * (ell * k) := by rw [hk]
    _ = (d * ell) * k := (Nat.mul_assoc d ell k).symm

/-- A factor remaining after removing the one available copy of `ell`
cannot still contain `ell`. No primality hypothesis is needed here. -/
theorem not_dvd_of_mul_dvd_of_square_not_dvd {M ell d : ℕ}
    (hsquare : ¬ ell ^ 2 ∣ M) (hd : d * ell ∣ M) : ¬ ell ∣ d := by
  intro helld
  obtain ⟨u, hu⟩ := helld
  obtain ⟨v, hv⟩ := hd
  apply hsquare
  refine ⟨u * v, ?_⟩
  rw [hv, hu]
  ring

/-- Exact quotient weights in an actual divisor pair. Positivity is used
only to justify cancellation of the positive divisor `d`. -/
theorem quotient_weight_relation {M ell d : ℕ}
    (hM : 0 < M) (hd : d * ell ∣ M) :
    M / d = ell * (M / (d * ell)) := by
  have hdM : d ∣ M := (dvd_mul_right d ell).trans hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM hM
  apply mul_left_cancel₀ hdpos.ne'
  calc
    d * (M / d) = M := Nat.mul_div_cancel' hdM
    _ = (d * ell) * (M / (d * ell)) := (Nat.mul_div_cancel' hd).symm
    _ = d * (ell * (M / (d * ell))) := Nat.mul_assoc d ell _

/-- The image of a representative is a divisor of `M`. -/
theorem mul_mem_divisors_of_mem_representatives {M ell d : ℕ}
    (hell : Nat.Prime ell) (hellM : ell ∣ M)
    (hd : d ∈ oddWeightRepresentatives M ell) : d * ell ∈ M.divisors := by
  obtain ⟨hdM, hodd, hnot⟩ := mem_oddWeightRepresentatives.mp hd
  exact Nat.mem_divisors.mpr
    ⟨mul_prime_dvd_of_dvd_of_not_dvd hell hellM (Nat.dvd_of_mem_divisors hdM) hnot,
      Nat.ne_zero_of_mem_divisors hdM⟩

/-- The quotient weight of the paired image remains odd. -/
theorem odd_weight_mul_of_mem_representatives {M ell d : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellM : ell ∣ M)
    (hd : d ∈ oddWeightRepresentatives M ell) : Odd (M / (d * ell)) := by
  have hmul : d * ell ∣ M :=
    Nat.dvd_of_mem_divisors (mul_mem_divisors_of_mem_representatives hell hellM hd)
  have hodd : Odd (M / d) := (mem_oddWeightRepresentatives.mp hd).2.1
  rw [quotient_weight_relation hM hmul] at hodd
  exact (Nat.odd_mul.mp hodd).2

/-- Every odd-weight divisor containing `ell` has the representative `d/ell`.
The square exclusion proves that this representative omits `ell`. -/
theorem div_mem_representatives {M ell d : ℕ}
    (hM : 0 < M) (hellOdd : Odd ell) (hsquare : ¬ ell ^ 2 ∣ M)
    (hd : d ∈ M.divisors) (hodd : Odd (M / d)) (helld : ell ∣ d) :
    d / ell ∈ oddWeightRepresentatives M ell := by
  have hproduct : (d / ell) * ell ∣ M := by
    simpa only [Nat.div_mul_cancel helld] using Nat.dvd_of_mem_divisors hd
  have hdiv : d / ell ∣ M := (dvd_mul_right (d / ell) ell).trans hproduct
  have hnot : ¬ ell ∣ d / ell :=
    not_dvd_of_mul_dvd_of_square_not_dvd hsquare hproduct
  have hweight : M / (d / ell) = ell * (M / d) := by
    simpa only [Nat.div_mul_cancel helld] using quotient_weight_relation hM hproduct
  have hodd' : Odd (M / (d / ell)) := by
    rw [hweight]
    exact Nat.odd_mul.mpr ⟨hellOdd, hodd⟩
  exact mem_oddWeightRepresentatives.mpr
    ⟨Nat.mem_divisors.mpr ⟨hdiv, hM.ne'⟩, hodd', hnot⟩

/-- Multiplication by a positive natural number is injective on all indices. -/
theorem pair_map_injective {ell : ℕ} (hell : 0 < ell) :
    Function.Injective (fun d : ℕ => d * ell) := by
  intro a b hab
  exact mul_right_cancel₀ hell.ne' hab

/-- No representative lies in the image: every image contains `ell`. -/
theorem representatives_disjoint_image (M ell : ℕ) :
    Disjoint (oddWeightRepresentatives M ell)
      ((oddWeightRepresentatives M ell).image fun d => d * ell) := by
  apply Finset.disjoint_left.mpr
  intro d hd himage
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp himage
  apply (mem_oddWeightRepresentatives.mp hd).2.2
  exact ⟨e, Nat.mul_comm e ell⟩

/-- The even-weight remainder is disjoint from both sides of the odd pairs. -/
theorem rest_disjoint_pairs {M ell : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellM : ell ∣ M) :
    Disjoint (evenWeightDivisors M)
      (oddWeightRepresentatives M ell ∪
        (oddWeightRepresentatives M ell).image (fun d => d * ell)) := by
  apply Finset.disjoint_left.mpr
  intro d hrest hpairs
  have heven : Even (M / d) := (mem_evenWeightDivisors.mp hrest).2
  obtain hrep | himage := Finset.mem_union.mp hpairs
  · exact (Nat.not_even_iff_odd.mpr (mem_oddWeightRepresentatives.mp hrep).2.1) heven
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp himage
    exact (Nat.not_even_iff_odd.mpr
      (odd_weight_mul_of_mem_representatives hM hell hellM he)) heven

/-- The full divisor set is exactly the even-weight remainder and the two
disjoint halves of the odd-weight pairing. -/
theorem divisors_eq_partition {M ell : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M) :
    M.divisors = evenWeightDivisors M ∪
      (oddWeightRepresentatives M ell ∪
        (oddWeightRepresentatives M ell).image (fun d => d * ell)) := by
  ext d
  constructor
  · intro hd
    obtain heven | hodd := Nat.even_or_odd (M / d)
    · exact Finset.mem_union.mpr (Or.inl (mem_evenWeightDivisors.mpr ⟨hd, heven⟩))
    · apply Finset.mem_union.mpr
      apply Or.inr
      apply Finset.mem_union.mpr
      by_cases helld : ell ∣ d
      · apply Or.inr
        exact Finset.mem_image.mpr
          ⟨d / ell, div_mem_representatives hM hellOdd hsquare hd hodd helld,
            Nat.div_mul_cancel helld⟩
      · exact Or.inl (mem_oddWeightRepresentatives.mpr ⟨hd, hodd, helld⟩)
  · intro hd
    obtain hrest | hpairs := Finset.mem_union.mp hd
    · exact (mem_evenWeightDivisors.mp hrest).1
    · obtain hrep | himage := Finset.mem_union.mp hpairs
      · exact (mem_oddWeightRepresentatives.mp hrep).1
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp himage
        exact mul_mem_divisors_of_mem_representatives hell hellM he

/-- The natural paired weights have the explicit factor `ell + 1`. -/
theorem pair_weight_sum_eq {M ell d : ℕ}
    (hM : 0 < M) (hd : d * ell ∣ M) :
    M / d + M / (d * ell) = (ell + 1) * (M / (d * ell)) := by
  rw [quotient_weight_relation hM hd]
  ring

/-- Oddness of `ell` makes the integer sum of actual paired weights even. -/
theorem pair_weights_two_dvd {M ell d : ℕ}
    (hM : 0 < M) (hellOdd : Odd ell) (hd : d * ell ∣ M) :
    (2 : ℤ) ∣ quotientWeight M d + quotientWeight M (d * ell) := by
  have hellTwo : (2 : ℕ) ∣ ell + 1 :=
    (hellOdd.add_odd (show Odd (1 : ℕ) from odd_one)).two_dvd
  have hnat : (2 : ℕ) ∣ M / d + M / (d * ell) := by
    rw [pair_weight_sum_eq hM hd]
    exact dvd_mul_of_dvd_left hellTwo (M / (d * ell))
  obtain ⟨k, hk⟩ := hnat
  refine ⟨(k : ℤ), ?_⟩
  change ((M / d : ℕ) : ℤ) + ((M / (d * ell) : ℕ) : ℤ) = (2 : ℤ) * (k : ℤ)
  exact_mod_cast hk

/-- Every member of the actual remainder has an even integer weight. -/
theorem rest_weight_two_dvd {M d : ℕ} (hd : d ∈ evenWeightDivisors M) :
    (2 : ℤ) ∣ quotientWeight M d := by
  obtain ⟨k, hk⟩ := (mem_evenWeightDivisors.mp hd).2.two_dvd
  refine ⟨(k : ℤ), ?_⟩
  change ((M / d : ℕ) : ℤ) = (2 : ℤ) * (k : ℤ)
  exact_mod_cast hk

/-- Paired-weight parity specialized to the constructed representative set. -/
theorem representative_weights_two_dvd {M ell d : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellOdd : Odd ell) (hellM : ell ∣ M)
    (hd : d ∈ oddWeightRepresentatives M ell) :
    (2 : ℤ) ∣ quotientWeight M d + quotientWeight M (d * ell) := by
  exact pair_weights_two_dvd hM hellOdd
    (Nat.dvd_of_mem_divisors (mul_mem_divisors_of_mem_representatives hell hellM hd))

/-- An odd complementary quotient cannot absorb any factor of four. This
supplies the support hypothesis of the separate cyclotomic bridge. -/
theorem four_dvd_of_dvd_of_odd_quotient {M d : ℕ}
    (hfour : 4 ∣ M) (hd : d ∣ M) (hodd : Odd (M / d)) : 4 ∣ d := by
  have hcop : Nat.Coprime 4 (M / d) := by
    simpa using (Nat.coprime_two_left.mpr hodd).pow_left 2
  have hproduct : 4 ∣ d * (M / d) := by
    simpa only [Nat.mul_div_cancel' hd] using hfour
  exact hcop.dvd_of_dvd_mul_right hproduct

/-- Representatives automatically have the two index properties required by
the cyclotomic coefficient-pair theorem whenever `4` divides `M`. -/
theorem representative_cyclotomic_index {M ell d : ℕ}
    (hfour : 4 ∣ M) (hd : d ∈ oddWeightRepresentatives M ell) :
    1 < d ∧ 4 ∣ d := by
  have hmem : d ∈ M.divisors := (mem_oddWeightRepresentatives.mp hd).1
  have hdFour : 4 ∣ d := four_dvd_of_dvd_of_odd_quotient hfour
    (Nat.dvd_of_mem_divisors hmem) (mem_oddWeightRepresentatives.mp hd).2.1
  have hdFourLe : 4 ≤ d := Nat.le_of_dvd (Nat.pos_of_mem_divisors hmem) hdFour
  exact ⟨lt_of_lt_of_le (by decide : (1 : ℕ) < 4) hdFourLe, hdFour⟩

/-- All six set/weight inputs of the generic weighted parity-pairing theorem,
proved from concrete number-theoretic hypotheses on `M` and `ell`.
Only the paired coefficient congruence is left for the polynomial argument. -/
theorem divisor_pairing_data {M ell : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M) :
    M.divisors = evenWeightDivisors M ∪
      (oddWeightRepresentatives M ell ∪
        (oddWeightRepresentatives M ell).image (fun d => d * ell)) ∧
    Disjoint (evenWeightDivisors M)
      (oddWeightRepresentatives M ell ∪
        (oddWeightRepresentatives M ell).image (fun d => d * ell)) ∧
    (∀ a ∈ oddWeightRepresentatives M ell, ∀ b ∈ oddWeightRepresentatives M ell,
      a * ell = b * ell → a = b) ∧
    Disjoint (oddWeightRepresentatives M ell)
      ((oddWeightRepresentatives M ell).image fun d => d * ell) ∧
    (∀ a ∈ evenWeightDivisors M, (2 : ℤ) ∣ quotientWeight M a) ∧
    (∀ a ∈ oddWeightRepresentatives M ell,
      (2 : ℤ) ∣ quotientWeight M a + quotientWeight M (a * ell)) := by
  refine ⟨divisors_eq_partition hM hell hellOdd hellM hsquare,
    rest_disjoint_pairs hM hell hellM, ?_, representatives_disjoint_image M ell, ?_, ?_⟩
  · intro a ha b hb hab
    exact pair_map_injective hell.pos hab
  · intro a ha
    exact rest_weight_two_dvd ha
  · intro a ha
    exact representative_weights_two_dvd hM hell hellOdd hellM ha

end OMA.Research.A086811.DivisorPairing
/- END component DivisorPairing.lean -/

/- BEGIN new integration declarations -/
/-!
# Generic conditional cyclotomic numerator parity

This proof combines the exact coefficient and divisor helpers. The numerical
input `M` is general: no primorial identity or choice of a Bertrand prime is
assumed to have been formalized here. The conclusion is integer numerator
parity, with no rational normalization or sign assertion.
-/

open scoped BigOperators

namespace OMA.Research.A086811.NumeratorParity

/-- On the concrete representatives, arithmetic membership supplies every
index/divisibility hypothesis needed by the cyclotomic coefficient bridge. -/
theorem coefficient_pair_eq_on_representatives {M n ell q d : ℕ}
    (hfour : 4 ∣ M) (hell : Nat.Prime ell) (hellM : ell ∣ M)
    (hq : Nat.Prime q) (hqM : ¬ q ∣ M)
    (hnell : n < 2 * ell) (hnq : n < q)
    (hd : d ∈ _root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell) :
    (Polynomial.cyclotomic d ℤ).coeff n + (Polynomial.cyclotomic (d * q) ℤ).coeff n =
      (Polynomial.cyclotomic (d * ell) ℤ).coeff n +
        (Polynomial.cyclotomic (d * ell * q) ℤ).coeff n := by
  obtain ⟨hdone, hdFour⟩ :=
    _root_.OMA.Research.A086811.DivisorPairing.representative_cyclotomic_index hfour hd
  have helld : ¬ ell ∣ d :=
    (_root_.OMA.Research.A086811.DivisorPairing.mem_oddWeightRepresentatives.mp hd).2.2
  have hdell : d * ell ∣ M := Nat.dvd_of_mem_divisors
    (_root_.OMA.Research.A086811.DivisorPairing.mul_mem_divisors_of_mem_representatives
      hell hellM hd)
  have hqdell : ¬ q ∣ d * ell := fun h => hqM (h.trans hdell)
  exact _root_.OMA.Research.A086811.Truncated.cyclotomic_pair_coeff_eq
    (R := ℤ) hdone hdFour hell hq helld hqdell hnell hnq

/-- Under the actual numerical pairing hypotheses, the full integer
cyclotomic numerator is even. All finite-set, weight, and coefficient inputs
of the generic parity helper are proved by the combined modules. -/
theorem two_dvd_cyclotomic_numerator {M n ell q : ℕ}
    (hM : 0 < M) (hfour : 4 ∣ M)
    (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M)
    (hq : Nat.Prime q) (hqM : ¬ q ∣ M)
    (hnell : n < 2 * ell) (hnq : n < q) :
    (2 : ℤ) ∣ ∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n) := by
  let c : ℕ → ℤ := fun d =>
    (Polynomial.cyclotomic d ℤ).coeff n + (Polynomial.cyclotomic (d * q) ℤ).coeff n
  obtain ⟨hcover, hrest_disjoint, hinj, hpair_disjoint, heven, hweights⟩ :=
    _root_.OMA.Research.A086811.DivisorPairing.divisor_pairing_data
      hM hell hellOdd hellM hsquare
  have hcoeffs :
      ∀ d ∈ _root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell,
        (2 : ℤ) ∣ c (d * ell) - c d := by
    intro d hd
    have hpair : c d = c (d * ell) := by
      simpa only [c] using
        coefficient_pair_eq_on_representatives hfour hell hellM hq hqM hnell hnq hd
    rw [← hpair, sub_self]
    exact dvd_zero 2
  simpa only [_root_.OMA.Research.A086811.DivisorPairing.quotientWeight, c] using
    _root_.OMA.Research.A086811.two_dvd_weighted_sum_of_pairing
      M.divisors
      (_root_.OMA.Research.A086811.DivisorPairing.evenWeightDivisors M)
      (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell)
      (fun d => d * ell)
      (_root_.OMA.Research.A086811.DivisorPairing.quotientWeight M)
      c hcover hrest_disjoint hinj hpair_disjoint heven hweights hcoeffs

end OMA.Research.A086811.NumeratorParity
/- END new integration declarations -/

/- END EXACT BODY: components/NumeratorParity.lean -/

/- BEGIN EXACT BODY: components/WeightedNormalization.lean -/

/-!
# Exact rational normalization and the odd-weight slice

These lemmas implement the denominator-clearing and parity-reduction steps in
the A086811 formula. The coefficient function is arbitrary and integer-valued;
connecting it with the rational cyclotomic coefficients is a separate obligation.

Status at authoring: not yet run through Lean.
-/

open scoped BigOperators

namespace OMA.Research.A086811

/-- The rational shape of the exact target, with an integer coefficient function. -/
def weightedAverage (M : ℕ) (c : ℕ → ℤ) : ℚ :=
  (M : ℚ) * ∑ d ∈ M.divisors, (c d : ℚ) / (2 * (d : ℚ))

/-- Twice the average is represented by this integer weighted numerator. -/
def weightedNumerator (M : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * c d

/-- Exact normalization, including the empty divisor sum at `M = 0`.
No truncating rational-to-integer conversion is used. -/
theorem two_mul_weightedAverage (M : ℕ) (c : ℕ → ℤ) :
    2 * weightedAverage M c = (weightedNumerator M c : ℚ) := by
  unfold weightedAverage weightedNumerator
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
  have hM : M ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : d ≠ 0 := by
    intro hz
    have hM0 : M = 0 := by simpa [hz] using hdvd
    exact hM hM0
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hquot : ((M / d : ℕ) : ℚ) * (d : ℚ) = (M : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd)
  rw [← hquot]
  field_simp [hdQ] <;> ring

theorem twice_weightedAverage_is_int (M : ℕ) (c : ℕ → ℤ) :
    ∃ z : ℤ, 2 * weightedAverage M c = (z : ℚ) := by
  exact ⟨weightedNumerator M c, two_mul_weightedAverage M c⟩

theorem weightedAverage_is_int_of_even_numerator (M : ℕ) (c : ℕ → ℤ)
    (h : (2 : ℤ) ∣ weightedNumerator M c) :
    ∃ z : ℤ, weightedAverage M c = (z : ℚ) := by
  exact exists_int_of_two_mul_eq_even (two_mul_weightedAverage M c) h

/-- On a set of indices with odd integer weights, replacing each weight by one
preserves the parity of the sum. The oddness hypothesis is written as `2 | w-1`. -/
theorem two_dvd_weighted_sum_of_odd_weights {α : Type*}
    (s : Finset α) (w c : α → ℤ)
    (hodd : ∀ a ∈ s, (2 : ℤ) ∣ w a - 1)
    (hc : (2 : ℤ) ∣ ∑ a ∈ s, c a) :
    (2 : ℤ) ∣ ∑ a ∈ s, w a * c a := by
  have hdiff : (2 : ℤ) ∣ ∑ a ∈ s, (w a - 1) * c a := by
    apply two_dvd_finset_sum
    intro a ha
    obtain ⟨k, hk⟩ := hodd a ha
    refine ⟨k * c a, ?_⟩
    rw [hk]
    ring
  have hsum : (∑ a ∈ s, w a * c a) =
      (∑ a ∈ s, (w a - 1) * c a) + ∑ a ∈ s, c a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hsum]
  exact dvd_add hdiff hc

/-- Reduces the full weighted sum to the unweighted odd-weight slice. -/
theorem two_dvd_weighted_sum_of_odd_slice {α : Type*} [DecidableEq α]
    (s evenPart oddPart : Finset α) (w c : α → ℤ)
    (hcover : s = evenPart ∪ oddPart) (hdisjoint : Disjoint evenPart oddPart)
    (heven : ∀ a ∈ evenPart, (2 : ℤ) ∣ w a)
    (hodd : ∀ a ∈ oddPart, (2 : ℤ) ∣ w a - 1)
    (hc : (2 : ℤ) ∣ ∑ a ∈ oddPart, c a) :
    (2 : ℤ) ∣ ∑ a ∈ s, w a * c a := by
  have hleft : (2 : ℤ) ∣ ∑ a ∈ evenPart, w a * c a := by
    apply two_dvd_finset_sum
    intro a ha
    obtain ⟨k, hk⟩ := heven a ha
    refine ⟨k * c a, ?_⟩
    rw [hk]
    ring
  rw [hcover, Finset.sum_union hdisjoint]
  exact dvd_add hleft (two_dvd_weighted_sum_of_odd_weights oddPart w c hodd hc)

end OMA.Research.A086811

/- END EXACT BODY: components/WeightedNormalization.lean -/

/- BEGIN NEW RATIONAL INTEGRATION TAIL -/
/-!
# Generic rational cyclotomic integrality

The numerator parity theorem is combined with the exact, unchanged w07
normalization. This module makes only the coefficient base change and the
generic integration steps; it does not reimplement denominator clearing.
-/

open scoped BigOperators

namespace OMA.Research.A086811.RationalIntegrality

/-- Rational cyclotomic coefficients are the casts of integer coefficients.
The final definitional step closes the ring-hom application explicitly. -/
theorem cyclotomic_coeff_rat_eq_int_cast (d n : ℕ) :
    (Polynomial.cyclotomic d ℚ).coeff n =
      (((Polynomial.cyclotomic d ℤ).coeff n : ℤ) : ℚ) := by
  rw [← Polynomial.map_cyclotomic_int d ℚ, Polynomial.coeff_map] <;> rfl

/-- The rational cyclotomic average has exactly the integer-coefficient
shape handled by the existing normalization theorem. -/
theorem cyclotomic_average_eq_weightedAverage (M n q : ℕ) :
    (M : ℚ) * ∑ d ∈ M.divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) =
      _root_.OMA.Research.A086811.weightedAverage M
        (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
          (Polynomial.cyclotomic (d * q) ℤ).coeff n) := by
  simp only [_root_.OMA.Research.A086811.weightedAverage,
    cyclotomic_coeff_rat_eq_int_cast, Int.cast_add]

/-- A general-`M` rational integrality theorem under the actual numerical
pairing hypotheses. The finite divisor sum is the literal cyclotomic sum
over the rationals, with denominator `2*d`.

No primorial specialization or nonnegativity conclusion is included. -/
theorem cyclotomic_average_is_int {M n ell q : ℕ}
    (hM : 0 < M) (hfour : 4 ∣ M)
    (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M)
    (hq : Nat.Prime q) (hqM : ¬ q ∣ M)
    (hnell : n < 2 * ell) (hnq : n < q) :
    ∃ z : ℤ, (M : ℚ) * ∑ d ∈ M.divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) = (z : ℚ) := by
  have hnum : (2 : ℤ) ∣ _root_.OMA.Research.A086811.weightedNumerator M
      (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n) := by
    simpa only [_root_.OMA.Research.A086811.weightedNumerator] using
      _root_.OMA.Research.A086811.NumeratorParity.two_dvd_cyclotomic_numerator
        hM hfour hell hellOdd hellM hsquare hq hqM hnell hnq
  obtain ⟨z, hz⟩ :=
    _root_.OMA.Research.A086811.weightedAverage_is_int_of_even_numerator M
      (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n) hnum
  exact ⟨z, (cyclotomic_average_eq_weightedAverage M n q).trans hz⟩

end OMA.Research.A086811.RationalIntegrality

/- END NEW RATIONAL INTEGRATION TAIL -/


/- Append this fragment to the exact standalone generic rational source. -/

open scoped BigOperators

namespace OMA.Research.A086811.RationalIntegrality.Guards

theorem rational_coefficient_cast (d n : ℕ) :
    (Polynomial.cyclotomic d ℚ).coeff n =
      (((Polynomial.cyclotomic d ℤ).coeff n : ℤ) : ℚ) :=
  @_root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_coeff_rat_eq_int_cast d n

theorem average_shape (M n q : ℕ) :
    (M : ℚ) * ∑ d ∈ M.divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) =
      _root_.OMA.Research.A086811.weightedAverage M
        (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
          (Polynomial.cyclotomic (d * q) ℤ).coeff n) :=
  @_root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_average_eq_weightedAverage M n q

theorem generic_rational_integrality {M n ell q : ℕ}
    (hM : 0 < M) (hfour : 4 ∣ M)
    (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M)
    (hq : Nat.Prime q) (hqM : ¬ q ∣ M)
    (hnell : n < 2 * ell) (hnq : n < q) :
    ∃ z : ℤ, (M : ℚ) * ∑ d ∈ M.divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) = (z : ℚ) :=
  @_root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_average_is_int
    M n ell q hM hfour hell hellOdd hellM hsquare hq hqM hnell hnq

end OMA.Research.A086811.RationalIntegrality.Guards


#print axioms _root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_coeff_rat_eq_int_cast
#print axioms _root_.OMA.Research.A086811.RationalIntegrality.Guards.rational_coefficient_cast
#print axioms _root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_average_eq_weightedAverage
#print axioms _root_.OMA.Research.A086811.RationalIntegrality.Guards.average_shape
#print axioms _root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_average_is_int
#print axioms _root_.OMA.Research.A086811.RationalIntegrality.Guards.generic_rational_integrality
