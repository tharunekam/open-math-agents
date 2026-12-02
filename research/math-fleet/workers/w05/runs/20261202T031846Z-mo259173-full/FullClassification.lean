import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

namespace MO259173.Registration

abbrev Point (m n : ℕ) := Fin n → ZMod m
abbrev RingFunction (m n : ℕ) := Point m n → ZMod m

/-- The proposed properties of a degree in a single modulus and arity. -/
def Admissible {m n : ℕ} (d : RingFunction m n → ℕ) : Prop :=
  (∀ P : MvPolynomial (Fin n) (ZMod m),
    d (fun x => MvPolynomial.eval x P) ≤ P.totalDegree) ∧
  (∀ f g, d (f + g) ≤ max (d f) (d g)) ∧
  (∀ f g, d (f * g) ≤ d f + d g) ∧
  (∀ (f : RingFunction m n) (s : Finset (Fin n)),
    (∀ x y : Point m n, (∀ i ∈ s, x i = y i) → f x = f y) →
    d f ≤ (m - 1) * s.card) ∧
  (∀ (k : ℕ) (fs : Fin k → RingFunction m n), (∑ i, d (fs i)) < n →
    ¬ ∃! x : Point m n, ∀ i, fs i x = 0)

/-- The full original question with all listed properties, classified by modulus. -/
def Classification : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ((∀ n : ℕ, ∃ d : RingFunction m n → ℕ, Admissible d) ↔
      ∃ p a : ℕ, Nat.Prime p ∧ m = p ^ (a + 1))

end MO259173.Registration

namespace MO259173.Negative
open Polynomial

/-- The top coefficient below a prime power detects divisibility of a shifted
Hamming weight. This form works for all exponents, including zero. -/
theorem choose_indicator (p a H : ℕ) (hp : p.Prime) :
    (((p ^ a - 1 + H).choose (p ^ a - 1) : ℕ) : ZMod p) =
      if p ^ a ∣ H then 1 else 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let Q := p ^ a
  have hQ : 0 < Q := pow_pos hp.pos _
  have hsmall : ¬ Q ≤ Q - 1 := by omega
  have period (j : ℕ) : (((j + Q).choose (Q - 1) : ℕ) : ZMod p) =
      (j.choose (Q - 1) : ZMod p) := by
    rw [← coeff_X_add_one_pow, ← coeff_X_add_one_pow, pow_add]
    have hf : ((X : (ZMod p)[X]) + 1) ^ Q = X ^ Q + 1 := by
      simpa [Q] using (add_pow_char_pow (X : (ZMod p)[X]) 1 p a)
    rw [hf, mul_add, coeff_add, coeff_mul_X_pow', if_neg hsmall, zero_add, mul_one]
  have periods (j k : ℕ) : (((j + Q * k).choose (Q - 1) : ℕ) : ZMod p) =
      (j.choose (Q - 1) : ZMod p) := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [Nat.mul_succ, ← Nat.add_assoc, period] using ih
  change (((Q - 1 + H).choose (Q - 1) : ℕ) : ZMod p) = if Q ∣ H then 1 else 0
  have splitWeight : Q - 1 + H = (Q - 1 + H % Q) + Q * (H / Q) := by
    rw [Nat.add_assoc, Nat.mod_add_div]
  rw [splitWeight, periods]
  split_ifs with hd
  · rw [Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.choose_self, Nat.cast_one]
  · have hpos : H % Q ≠ 0 := fun hz => hd (Nat.dvd_of_mod_eq_zero hz)
    have hlt := Nat.mod_lt H hQ
    have he : Q - 1 + H % Q = H % Q - 1 + Q := by omega
    rw [he, period, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

end MO259173.Negative

namespace MO259173.Negative
open MO259173.Registration

variable {m n : ℕ}

def Weight (x : Point m n) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

lemma weight_zero_iff (x : Point m n) : Weight x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have he : (Finset.univ.filter fun i => x i ≠ 0) = ∅ := Finset.card_eq_zero.mp hx
    funext i
    by_contra h
    have hi : i ∈ Finset.univ.filter (fun j => x j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    simp [he] at hi
  · rintro rfl
    simp [Weight]

lemma weight_le (x : Point m n) : Weight x ≤ n := by
  simpa [Weight] using Finset.card_le_univ (Finset.univ.filter fun i => x i ≠ 0)

def Mon (s : Finset (Fin n)) (c : ZMod m) : RingFunction m n :=
  fun x => if ∀ i ∈ s, x i ≠ 0 then c else 0

def Elem (j : ℕ) (c : ZMod m) : RingFunction m n :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j, Mon s c

lemma elem_apply (x : Point m n) (j : ℕ) (c : ZMod m) :
    Elem j c x = ((Weight x).choose j : ZMod m) * c := by
  classical
  have hfilter :
      ((Finset.univ : Finset (Fin n)).powersetCard j).filter
        (fun s => ∀ i ∈ s, x i ≠ 0) =
        (Finset.univ.filter (fun i => x i ≠ 0)).powersetCard j := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
    simp only [Finset.mem_univ, true_and]
    simp [and_comm]
  simp only [Elem, Finset.sum_apply, Mon]
  rw [← Finset.sum_filter, hfilter]
  simp [Weight, nsmul_eq_mul]

lemma degree_sum_le {d : RingFunction m n → ℕ} (hd : Admissible d)
    {α : Type*} (s : Finset α) (f : α → RingFunction m n) (k : ℕ)
    (hb : ∀ i ∈ s, d (f i) ≤ k) : d (∑ i ∈ s, f i) ≤ k := by
  classical
  have hzero : d 0 ≤ 0 := by simpa using hd.2.2.2.1 0 ∅ (by intros; rfl)
  induction s using Finset.induction_on with
  | empty => simpa using hzero.trans (Nat.zero_le k)
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hd.2.1 _ _).trans (max_le (hb i (Finset.mem_insert_self ..))
          (ih fun j hj => hb j (Finset.mem_insert_of_mem hj)))

lemma degree_elem {d : RingFunction m n → ℕ} (hd : Admissible d) (j : ℕ) (c : ZMod m) :
    d (Elem j c) ≤ (m - 1) * j := by
  apply degree_sum_le hd
  intro s hs
  rw [← (Finset.mem_powersetCard.mp hs).2]
  apply hd.2.2.2.1
  intro x y hxy
  have he : (∀ i ∈ s, x i ≠ 0) ↔ (∀ i ∈ s, y i ≠ 0) := by
    constructor
    · intro hx i hi
      simpa only [← hxy i hi] using hx i hi
    · intro hy i hi
      simpa only [hxy i hi] using hy i hi
  simp only [Mon, he]

/-- The residue-valued multiple of the shifted-binomial zero test. -/
def Detector (b : ℕ) (c : ZMod m) : RingFunction m n :=
  fun x => c * (1 - ((b + Weight x).choose b : ZMod m))

lemma detector_expansion (b : ℕ) (c : ZMod m) :
    (Detector b c : RingFunction m n) = (fun _ => c) +
      ∑ t ∈ Finset.antidiagonal b, Elem t.2 (-c * (b.choose t.1 : ZMod m)) := by
  funext x
  simp only [Detector, Pi.add_apply, Finset.sum_apply, elem_apply, Nat.add_choose_eq,
    Nat.cast_sum, Nat.cast_mul]
  rw [mul_sub, mul_one, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

lemma degree_detector {d : RingFunction m n → ℕ} (hd : Admissible d)
    (b : ℕ) (c : ZMod m) : d (Detector b c) ≤ (m - 1) * b := by
  rw [detector_expansion]
  apply (hd.2.1 _ _).trans
  apply max_le
  · have hc : d (fun _ => c) ≤ 0 := by simpa using hd.2.2.2.1 (fun _ => c) ∅ (by intros; rfl)
    exact hc.trans (Nat.zero_le _)
  · apply degree_sum_le hd
    intro t ht
    have ht' := Finset.mem_antidiagonal.mp ht
    exact (degree_elem hd _ _).trans (Nat.mul_le_mul_left _ (by omega))

end MO259173.Negative

namespace MO259173.Negative

/-- Multiplication by m/p embeds each integer residue modulo p in the
additive subgroup of order p in ZMod m. -/
lemma scale_zero_iff {m p : ℕ} (hm : 0 < m) (hpm : p ∣ m) (z : ℤ) :
    (m / p : ℕ) * (z : ZMod m) = 0 ↔ (z : ZMod p) = 0 := by
  have hfact : m / p * p = m := Nat.div_mul_cancel hpm
  have hk : (m / p : ℕ) ≠ 0 := by intro h; simp [h] at hfact; omega
  have hz : (↑(m / p) : ZMod m) * z = (((m / p : ℕ) : ℤ) * z : ℤ) := by rw [Int.cast_mul, Int.cast_natCast]
  rw [hz, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hi : (m : ℤ) = ((m / p : ℕ) : ℤ) * p := by exact_mod_cast hfact.symm
  rw [hi]
  exact mul_dvd_mul_iff_left (by exact_mod_cast hk)

/-- Distinct prime-order subgroups have trivial intersection, also when either
prime square divides m. -/
lemma scaled_sum_zero_iff {m p q : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) (x y : ℤ) :
    (↑(m / p) : ZMod m) * x + (↑(m / q) : ZMod m) * y = 0 ↔
    (x : ZMod p) = 0 ∧ (y : ZMod q) = 0 := by
  constructor
  · intro h
    let _ : Fact q.Prime := ⟨hq⟩
    have hpz : (p : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hh => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hh).symm
    have hpx : (↑(m / p) : ZMod m) * (((p : ℤ) * x : ℤ) : ZMod m) = 0 := by
      apply (scale_zero_iff hm hpm _).2
      simp
    have hyy : (↑(m / q) : ZMod m) * (((p : ℤ) * y : ℤ) : ZMod m) = 0 := by
      calc
        _ = (p : ZMod m) * ((↑(m / p) : ZMod m) * x + (↑(m / q) : ZMod m) * y) -
            (↑(m / p) : ZMod m) * (((p : ℤ) * x : ℤ) : ZMod m) := by push_cast; ring
        _ = 0 := by rw [h, hpx]; simp
    have hpy := (scale_zero_iff hm hqm _).1 hyy
    push_cast at hpy
    have hy := (mul_eq_zero.mp hpy).resolve_left hpz
    have hqy := (scale_zero_iff hm hqm y).2 hy
    rw [hqy, add_zero] at h
    exact ⟨(scale_zero_iff hm hpm x).1 h, hy⟩
  · rintro ⟨hx, hy⟩
    rw [(scale_zero_iff hm hpm x).2 hx, (scale_zero_iff hm hqm y).2 hy, zero_add]

end MO259173.Negative

namespace MO259173.Negative
open MO259173.Registration

private def Shifted (b h : ℕ) : ℤ := 1 - ((b + h).choose b : ℕ)

private lemma shifted_zero_iff (p a h : ℕ) (hp : p.Prime) :
    ((Shifted (p ^ a - 1) h : ℤ) : ZMod p) = 0 ↔ p ^ a ∣ h := by
  let _ : Fact p.Prime := ⟨hp⟩
  simp only [Shifted, Int.cast_sub, Int.cast_one, Int.cast_natCast, choose_indicator p a h hp]
  split_ifs <;> simp_all

private lemma admissible_range {m A B : ℕ} (hm : 2 ≤ m) (hA : m < A) (hB : m < B) :
    (m - 1) * max (A - 1) (B - 1) + 1 < A * B := by
  have hpos : 0 < m := by omega
  let D := max (A - 1) (B - 1)
  have hab : (m - 1) * D ≤ m * D := Nat.mul_le_mul_right D (Nat.sub_le _ _)
  rcases le_total A B with h | h
  · have hD : D < B := by dsimp [D]; omega
    have h₁ := Nat.mul_lt_mul_of_pos_left hD hpos
    have h₂ := Nat.mul_lt_mul_of_pos_right hA (by omega : 0 < B)
    change (m - 1) * D + 1 < A * B
    omega
  · have hD : D < A := by dsimp [D]; omega
    have h₁ := Nat.mul_lt_mul_of_pos_left hD hpos
    have h₂ := Nat.mul_lt_mul_of_pos_right hB (by omega : 0 < A)
    change (m - 1) * D + 1 < A * B
    rw [Nat.mul_comm A B]
    omega

/-- An explicit arity where admissibility is impossible, for any two different
prime divisors of the modulus. The powers need only exceed the modulus. -/
theorem incompatible_of_prime_divisors {m p q a b : ℕ} (hm : 2 ≤ m)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m)
    (hA : m < p ^ a) (hB : m < q ^ b) :
    let n := (m - 1) * max (p ^ a - 1) (q ^ b - 1) + 1
    ¬ ∃ d : RingFunction m n → ℕ, Admissible d := by
  let n := (m - 1) * max (p ^ a - 1) (q ^ b - 1) + 1
  change ¬ ∃ d : RingFunction m n → ℕ, Admissible d
  rintro ⟨d, hd⟩
  let F : RingFunction m n :=
    Detector (p ^ a - 1) (↑(m / p)) + Detector (q ^ b - 1) (↑(m / q))
  have hdeg : d F < n := by
    apply Nat.lt_succ_of_le
    apply (hd.2.1 _ _).trans
    apply max_le
    · exact (degree_detector hd _ _).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
    · exact (degree_detector hd _ _).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  have hiff (x : Point m n) : F x = 0 ↔ x = 0 := by
    let H := Weight x
    have heval : F x = (↑(m / p) : ZMod m) * (Shifted (p ^ a - 1) H : ℤ) +
        (↑(m / q) : ZMod m) * (Shifted (q ^ b - 1) H : ℤ) := by
      simp only [F, Pi.add_apply, Detector, Shifted, H, Int.cast_sub, Int.cast_one,
        Int.cast_natCast]
    rw [heval, scaled_sum_zero_iff (by omega) hp hq hpq hpm hqm,
      shifted_zero_iff p a H hp, shifted_zero_iff q b H hq, ← weight_zero_iff]
    change _ ↔ H = 0
    constructor
    · rintro ⟨h₁, h₂⟩
      have hcop := Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hpq)
      have hab := hcop.mul_dvd_of_dvd_of_dvd h₁ h₂
      have hlt : H < p ^ a * q ^ b := (weight_le x).trans_lt (admissible_range hm hA hB)
      by_contra hne
      exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hab)
    · intro hzero
      rw [hzero]
      exact ⟨dvd_zero _, dvd_zero _⟩
  apply hd.2.2.2.2 1 (fun _ => F) (by simpa using hdeg)
  simpa using (show ∃! x : Point m n, F x = 0 from
    ⟨0, (hiff 0).2 rfl, fun x hx => (hiff x).1 hx⟩)

/-- The necessary direction of the arbitrary-function classification, with
exactly the arities and quantifiers of `Registration.Classification`. -/
theorem prime_power_of_admissible {m : ℕ} (hm : 2 ≤ m)
    (hall : ∀ n : ℕ, ∃ d : RingFunction m n → ℕ, Admissible d) :
    ∃ p a : ℕ, p.Prime ∧ m = p ^ (a + 1) := by
  have primePower : IsPrimePow m := by
    by_contra hn
    obtain ⟨p, hp', q, hq', hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hm).1 hn
    obtain ⟨hp, hpm, _⟩ := Nat.mem_primeFactors.mp hp'
    obtain ⟨hq, hqm, _⟩ := Nat.mem_primeFactors.mp hq'
    exact incompatible_of_prime_divisors hm hp hq hpq hpm hqm
      (Nat.lt_pow_self hp.one_lt) (Nat.lt_pow_self hq.one_lt) (hall _)
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff m).1 primePower
  cases k with
  | zero => omega
  | succ a => exact ⟨p, a, hp, he.symm⟩

end MO259173.Negative

/- A degree certificate is a finite family of local Boolean predicates. Its
value is the number of true predicates, reduced modulo the target modulus. -/
namespace MO259173.Positive

def DependsOn {ι V : Type} (s : Finset ι) (f : Finset ι → V) : Prop :=
  ∀ x y, (∀ i ∈ s, i ∈ x ↔ i ∈ y) → f x = f y

structure Atom (ι : Type) where
  support : Finset ι
  fires : Finset ι → Prop
  localOn : DependsOn support fires

structure Family (ι : Type) where
  Index : Type
  [finiteIndex : Finite Index]
  atom : Index → Atom ι

attribute [instance] Family.finiteIndex

noncomputable def Family.weight {ι : Type} (P : Family ι) (x : Finset ι) : ℕ :=
  Nat.card {i : P.Index // (P.atom i).fires x}

def Family.Bounded {ι : Type} (P : Family ι) (d : ℕ) : Prop :=
  ∀ i, (P.atom i).support.card ≤ d

def Represents {ι : Type} (m d : ℕ) (f : Finset ι → ZMod m) : Prop :=
  ∃ P : Family ι, P.Bounded d ∧ ∀ x, (P.weight x : ZMod m) = f x

theorem Represents.mono {ι : Type} {m d e : ℕ} {f : Finset ι → ZMod m}
    (h : Represents m d f) (hle : d ≤ e) : Represents m e f := by
  obtain ⟨P, hP, hf⟩ := h
  exact ⟨P, fun i => (hP i).trans hle, hf⟩

def Family.append {ι : Type} (P Q : Family ι) : Family ι where
  Index := P.Index ⊕ Q.Index
  atom := Sum.elim P.atom Q.atom

theorem Family.weight_append {ι : Type} (P Q : Family ι) (x : Finset ι) :
    (P.append Q).weight x = P.weight x + Q.weight x := by
  let A := {i : P.Index // (P.atom i).fires x}
  let B := {j : Q.Index // (Q.atom j).fires x}
  let E : {i : P.Index ⊕ Q.Index // ((P.append Q).atom i).fires x} ≃ A ⊕ B :=
    { toFun := fun i => match i with
        | ⟨.inl a, ha⟩ => .inl ⟨a, ha⟩
        | ⟨.inr b, hb⟩ => .inr ⟨b, hb⟩
      invFun := fun z => match z with
        | .inl a => ⟨.inl a.val, a.property⟩
        | .inr b => ⟨.inr b.val, b.property⟩
      left_inv := by rintro ⟨a | b, h⟩ <;> rfl
      right_inv := by rintro (⟨a, ha⟩ | ⟨b, hb⟩) <;> rfl }
  exact (Nat.card_congr E).trans Nat.card_sum

theorem Represents.add {ι : Type} {m d e : ℕ} {f g : Finset ι → ZMod m}
    (hf : Represents m d f) (hg : Represents m e g) :
    Represents m (max d e) (f + g) := by
  obtain ⟨P, hp, hP⟩ := hf
  obtain ⟨Q, hq, hQ⟩ := hg
  refine ⟨P.append Q, ?_, ?_⟩
  · intro i
    cases i with
    | inl i => exact (hp i).trans (le_max_left ..)
    | inr j => exact (hq j).trans (le_max_right ..)
  · intro x
    rw [Family.weight_append, Nat.cast_add, hP, hQ]
    rfl

noncomputable def Atom.both {ι : Type} (a b : Atom ι) : Atom ι := by
  classical
  exact
    { support := a.support ∪ b.support
      fires := fun x => a.fires x ∧ b.fires x
      localOn := by
        intro x y hxy
        dsimp only
        rw [a.localOn x y (fun j hj => hxy j (Finset.mem_union_left _ hj)),
          b.localOn x y (fun j hj => hxy j (Finset.mem_union_right _ hj))] }

noncomputable def Family.pairs {ι : Type} (P Q : Family ι) : Family ι where
  Index := P.Index × Q.Index
  atom := fun ij => (P.atom ij.1).both (Q.atom ij.2)

theorem Family.weight_pairs {ι : Type} (P Q : Family ι) (x : Finset ι) :
    (P.pairs Q).weight x = P.weight x * Q.weight x := by
  let E : {ij : P.Index × Q.Index // ((P.pairs Q).atom ij).fires x} ≃
      {i : P.Index // (P.atom i).fires x} × {j : Q.Index // (Q.atom j).fires x} :=
    { toFun := fun ⟨⟨i,j⟩, h⟩ => (⟨i,h.1⟩,⟨j,h.2⟩)
      invFun := fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩ => ⟨(i,j),hi,hj⟩
      left_inv := by rintro ⟨⟨i,j⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩; rfl }
  exact (Nat.card_congr E).trans (Nat.card_prod _ _)

theorem Represents.mul {ι : Type} {m d e : ℕ} {f g : Finset ι → ZMod m}
    (hf : Represents m d f) (hg : Represents m e g) :
    Represents m (d + e) (f * g) := by
  classical
  obtain ⟨P, hp, hP⟩ := hf
  obtain ⟨Q, hq, hQ⟩ := hg
  refine ⟨P.pairs Q, ?_, ?_⟩
  · intro i
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hp i.1) (hq i.2))
  · intro x
    rw [Family.weight_pairs, Nat.cast_mul, hP, hQ]
    rfl

/-- Every locally supported function is a sum of threshold indicators on the same support. -/
theorem represents_of_dependsOn {ι : Type} {m : ℕ} [NeZero m]
    (f : Finset ι → ZMod m) (s : Finset ι) (hs : DependsOn s f) :
    Represents m s.card f := by
  let P : Family ι :=
    { Index := Fin m
      atom := fun j =>
        { support := s
          fires := fun x => j.val < (f x).val
          localOn := fun x y h => by dsimp only; rw [hs x y h] } }
  refine ⟨P, fun _ => le_rfl, ?_⟩
  intro x
  let E : {i : Fin m // (P.atom i).fires x} ≃ Fin (f x).val :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨⟨i.val,i.isLt.trans (f x).val_lt⟩,i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : P.weight x = (f x).val :=
    (Nat.card_congr E).trans (Nat.card_fin _)
  rw [hcard, ZMod.natCast_zmod_val]

theorem represents_const {ι : Type} {m : ℕ} [NeZero m] (c : ZMod m) :
    Represents m 0 (fun _ : Finset ι => c) :=
  represents_of_dependsOn (fun _ => c) ∅ (fun _ _ _ => rfl)

end MO259173.Positive

namespace MO259173.Positive

noncomputable section

open Finset
open scoped Classical

private theorem signed_sum_atom {ι R : Type} [Fintype ι] [CommRing R]
    (a : Atom ι) (ha : a.support.card < Fintype.card ι) :
    ∑ t ∈ (univ : Finset ι).powerset,
        (-1 : R) ^ t.card * (if a.fires t then 1 else 0) = 0 := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show a.support.card < (Finset.univ : Finset ι).card by simpa using ha)
  let s := (Finset.univ : Finset ι).erase j
  have hjs : j ∉ s := Finset.notMem_erase _ _
  have huniv : insert j s = univ := Finset.insert_erase (Finset.mem_univ _)
  let g := fun t : Finset ι => (-1 : R) ^ t.card * (if a.fires t then 1 else 0)
  change ∑ t ∈ (univ : Finset ι).powerset, g t = 0
  rw [← huniv, Finset.sum_powerset_insert hjs]
  have hneg : ∑ t ∈ s.powerset, g (insert j t) = ∑ t ∈ s.powerset, -g t := by
    apply Finset.sum_congr rfl
    intro t ht
    have hjt : j ∉ t := fun h => hjs ((Finset.mem_powerset.mp ht) h)
    have hfire : a.fires (insert j t) = a.fires t :=
      a.localOn _ _ fun i hi => by
        have hij : i ≠ j := by rintro rfl; exact hj hi
        simp [hij]
    by_cases h : a.fires t <;> simp [g, hfire, h, Finset.card_insert_of_notMem hjt, pow_succ]
  rw [hneg, Finset.sum_neg_distrib, add_neg_cancel]

theorem signed_sum_zero_of_represents {ι : Type} [Fintype ι] {m d : ℕ}
    {f : Finset ι → ZMod m} (hf : Represents m d f) (hd : d < Fintype.card ι) :
    ∑ t ∈ (univ : Finset ι).powerset, (-1 : ZMod m) ^ t.card * f t = 0 := by
  classical
  obtain ⟨P, hP, heval⟩ := hf
  let _ := Fintype.ofFinite P.Index
  have hval (t : Finset ι) :
      f t = ∑ i : P.Index, (if (P.atom i).fires t then (1 : ZMod m) else 0) := by
    rw [← heval, Family.weight, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_boole]
  simp_rw [hval, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => signed_sum_atom (P.atom i) ((hP i).trans_lt hd)

theorem cube_singleton_lower_bound {ι : Type} [Fintype ι] {m d : ℕ} [Nontrivial (ZMod m)]
    (h : Represents m d (fun x : Finset ι => if x = ∅ then 1 else 0)) :
    Fintype.card ι ≤ d := by
  classical
  by_contra! hlt
  have hz := signed_sum_zero_of_represents h hlt
  simp at hz

end
end MO259173.Positive

namespace MO259173.Positive

open Finset
open scoped Classical

noncomputable section

def Family.ones {ι : Type} (b : ℕ) : Family ι where
  Index := Fin b
  atom := fun _ => ⟨∅, fun _ => True, fun _ _ _ => rfl⟩

theorem Family.weight_ones {ι : Type} (b : ℕ) (x : Finset ι) :
    (Family.ones b).weight x = b := by
  let E : {i : Fin b // ((Family.ones (ι := ι) b).atom i).fires x} ≃ Fin b :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr E).trans (Nat.card_fin _)

def Family.choose {ι : Type} (P : Family ι) (b : ℕ) : Family ι where
  Index := {s : Finset P.Index // s.card = b}
  finiteIndex := by let _ := Fintype.ofFinite P.Index; infer_instance
  atom := fun s =>
    { support := s.val.biUnion fun i => (P.atom i).support
      fires := fun x => ∀ i ∈ s.val, (P.atom i).fires x
      localOn := by
        intro x y h
        apply propext
        constructor
        · intro hx i hi
          rw [← (P.atom i).localOn x y
                (fun j hj => h j (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩))]
          exact hx i hi
        · intro hy i hi
          rw [(P.atom i).localOn x y
                (fun j hj => h j (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩))]
          exact hy i hi }

theorem Family.weight_choose {ι : Type} (P : Family ι) (b : ℕ) (x : Finset ι) :
    (P.choose b).weight x = (P.weight x).choose b := by
  classical
  let _ := Fintype.ofFinite P.Index
  let active := Finset.univ.filter fun i => (P.atom i).fires x
  let E : {S : (P.choose b).Index // ((P.choose b).atom S).fires x}
      ≃ (active.powersetCard b) :=
    { toFun := fun S =>
        ⟨S.val.val, Finset.mem_powersetCard.mpr
          ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.property i hi⟩,
            S.val.property⟩⟩
      invFun := fun S =>
        ⟨⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩,
          fun i hi => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp S.property).1 hi)).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : P.weight x = active.card := by
    rw [Family.weight, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change Nat.card _ = _
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, hc]

theorem Family.bounded_choose {ι : Type} (P : Family ι) {b d : ℕ} (h : P.Bounded d) :
    (P.choose b).Bounded (b*d) := by
  intro s
  change (s.val.biUnion fun i => (P.atom i).support).card ≤ b*d
  calc
    _ ≤ s.val.card * d := Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => h i)
    _ = b * d := congrArg (fun j => j*d) s.property

theorem represents_zero_indicator {ι : Type} {p a d : ℕ} (hp : p.Prime)
    {f : Finset ι → ZMod (p^a)} (hf : Represents (p^a) d f) :
    Represents p ((p^a-1)*d) (fun x => if f x = 0 then 1 else 0) := by
  obtain ⟨P, hP, heval⟩ := hf
  let Q := (Family.ones (p^a-1)).append P
  have hQ : Q.Bounded d := by
    intro i
    cases i with
    | inl j => exact Nat.zero_le _
    | inr j => exact hP j
  refine ⟨Q.choose (p^a-1), Q.bounded_choose hQ, fun x => ?_⟩
  rw [Family.weight_choose]
  have hw : Q.weight x = p^a-1+P.weight x := by
    exact (Family.weight_append _ _ _).trans (by rw [Family.weight_ones])
  rw [hw, MO259173.Negative.choose_indicator _ _ _ hp]
  have hz : (p^a ∣ P.weight x) ↔ f x = 0 := by
    rw [← heval, ZMod.natCast_eq_zero_iff]
  simp only [hz]

end
end MO259173.Positive

namespace MO259173.Positive
open scoped Classical

theorem represents_finset_prod {ι κ : Type} {m : ℕ} [NeZero m]
    (t : Finset κ) (f : κ → Finset ι → ZMod m) (degrees : κ → ℕ)
    (h : ∀ i ∈ t, Represents m (degrees i) (f i)) :
    Represents m (∑ i ∈ t, degrees i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact represents_const (ι := ι) (1 : ZMod m)
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- On a Boolean cube, a system modulo a prime power with the empty set as its
unique common root must have total degree at least the cube size divided by pᵃ−1. -/
theorem boolean_system_bound {ι κ : Type} [Fintype ι] [Fintype κ] {p a : ℕ}
    (hp : p.Prime) (f : κ → Finset ι → ZMod (p^a)) (d : κ → ℕ)
    (hd : ∀ i, Represents (p^a) (d i) (f i))
    (hz : ∀ x : Finset ι, (∀ i, f i x = 0) ↔ x = ∅) :
    Fintype.card ι ≤ (p^a-1) * ∑ i, d i := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let g (i : κ) (x : Finset ι) : ZMod p := if f i x = 0 then 1 else 0
  have hrep := represents_finset_prod Finset.univ g (fun i => (p^a-1)*d i)
    (fun i _ => represents_zero_indicator hp (hd i))
  have hprod : (∏ i, g i) = fun x : Finset ι => if x = ∅ then 1 else 0 := by
    funext x
    rw [Finset.prod_apply]
    by_cases h : x = ∅
    · rw [if_pos h]
      exact Finset.prod_eq_one (fun i _ => if_pos ((hz x).2 h i))
    · rw [if_neg h]
      have hn : ¬ ∀ i, f i x = 0 := fun ha => h ((hz x).1 ha)
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])
  rw [hprod] at hrep
  simpa only [Finset.mul_sum] using cube_singleton_lower_bound hrep

end MO259173.Positive

namespace MO259173.Positive

/-- A finite sum preserves a common upper bound on Boolean support degrees. -/
theorem represents_finset_sum {ι κ : Type} {m d : ℕ} [NeZero m]
    (s : Finset κ) (f : κ → Finset ι → ZMod m)
    (h : ∀ i ∈ s, Represents m d (f i)) : Represents m d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (represents_const (ι := ι) (0 : ZMod m)).mono (Nat.zero_le d)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa using (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Substituting degree-one Boolean functions for the variables bounds the
Boolean degree by the ordinary total degree of each polynomial representative. -/
theorem represents_polynomial {ι σ : Type} {m : ℕ} [NeZero m]
    (vars : σ → Finset ι → ZMod m) (hvars : ∀ i, Represents m 1 (vars i))
    (P : MvPolynomial σ (ZMod m)) :
    Represents m P.totalDegree (fun t => MvPolynomial.eval (fun i => vars i t) P) := by
  classical
  have hpow (i : σ) (e : ℕ) : Represents m e (vars i ^ e) := by
    induction e with
    | zero =>
      rw [pow_zero]
      exact represents_const (ι := ι) (1 : ZMod m)
    | succ e ih => simpa only [pow_succ] using ih.mul (hvars i)
  let term (s : σ →₀ ℕ) : Finset ι → ZMod m :=
    (fun _ => P.coeff s) * ∏ i ∈ s.support, vars i ^ s i
  have ht (s : σ →₀ ℕ) (hs : s ∈ P.support) : Represents m P.totalDegree (term s) := by
    have hprod := represents_finset_prod s.support (fun i => vars i ^ s i) (fun i => s i)
      (fun i _ => hpow i (s i))
    apply ((represents_const (ι := ι) (P.coeff s)).mul hprod).mono
    simpa only [Nat.zero_add, Finsupp.sum] using (MvPolynomial.le_totalDegree hs)
  have he : (fun t => MvPolynomial.eval (fun i => vars i t) P) = ∑ s ∈ P.support, term s := by
    funext t
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, Finset.sum_apply, term,
      Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, Finsupp.prod]
  rw [he]
  exact represents_finset_sum P.support term ht

end MO259173.Positive

namespace MO259173.Positive
open MO259173.Registration
open scoped Classical

noncomputable section

abbrev Bits (m n : ℕ) := Fin n × Fin (m-1)

def blockWeight {m n : ℕ} (t : Finset (Bits m n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin (m-1) => (i,j) ∈ t).card

def expand {m n : ℕ} (u : Point m n) (t : Finset (Bits m n)) : Point m n :=
  fun i => u i + (blockWeight t i : ZMod m)

theorem expand_empty {m n : ℕ} (u : Point m n) : expand u ∅ = u := by
  funext i
  simp [expand, blockWeight]

theorem expand_eq_anchor_iff {m n : ℕ} [NeZero m] (u : Point m n)
    (t : Finset (Bits m n)) : expand u t = u ↔ t = ∅ := by
  constructor
  · intro H
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,j⟩ hij
    have hp : 0 < blockWeight t i :=
      Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    have hb : blockWeight t i ≤ m-1 := by
      simpa [blockWeight] using Finset.card_le_univ (Finset.univ.filter fun j : Fin (m-1) => (i,j) ∈ t)
    have hpos := NeZero.pos m
    have hz : (blockWeight t i : ZMod m) = 0 := by
      simpa [expand] using congrFun H i
    exact (Nat.not_dvd_of_pos_of_lt hp (by omega : blockWeight t i < m)) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · rintro rfl
    exact expand_empty _

def AnchoredBound {m n : ℕ} (d : ℕ) (f : RingFunction m n) : Prop :=
  ∀ u : Point m n, Represents m d (fun t => f (expand u t))

theorem anchored_local_bound {m n : ℕ} [NeZero m] (f : RingFunction m n)
    (s : Finset (Fin n))
    (hf : ∀ x y : Point m n, (∀ i ∈ s, x i = y i) → f x = f y) :
    AnchoredBound ((m-1)*s.card) f := by
  intro u
  let v := s ×ˢ (Finset.univ : Finset (Fin (m-1)))
  have hv : DependsOn v (fun t => f (expand u t)) := by
    intro t t' h
    apply hf
    intro i hi
    have hq : (Finset.univ.filter fun j : Fin (m-1) => (i,j) ∈ t) =
        (Finset.univ.filter fun j : Fin (m-1) => (i,j) ∈ t') := by
      apply Finset.filter_congr
      intro j hj
      exact h (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)
    simp only [expand, blockWeight, hq]
  have hb := represents_of_dependsOn _ v hv
  simpa only [v, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm] using hb

private theorem exists_anchored_bound {m n : ℕ} [NeZero m] (f : RingFunction m n) :
    ∃ d, AnchoredBound d f :=
  ⟨_, anchored_local_bound f Finset.univ (fun _ _ h => congrArg f (funext fun i => h i (Finset.mem_univ _)))⟩

def degree {m n : ℕ} [NeZero m] (f : RingFunction m n) : ℕ :=
  Nat.find (exists_anchored_bound f)

theorem degree_spec {m n : ℕ} [NeZero m] (f : RingFunction m n) :
    AnchoredBound (degree f) f := Nat.find_spec (exists_anchored_bound f)

theorem degree_le {m n d : ℕ} [NeZero m] {f : RingFunction m n} (h : AnchoredBound d f) :
    degree f ≤ d := Nat.find_min' _ h

private def coordinateBits {m n : ℕ} (i : Fin n) : Family (Bits m n) where
  Index := Fin (m-1)
  atom := fun j =>
    { support := {(i,j)}
      fires := fun t => (i,j) ∈ t
      localOn := by
        intro x y h
        exact propext (h (i,j) (Finset.mem_singleton_self _)) }

theorem represents_coordinate {m n : ℕ} [NeZero m] (u : Point m n) (i : Fin n) :
    Represents m 1 (fun t => expand u t i) := by
  have h : Represents m 1 (fun t : Finset (Bits m n) => (blockWeight t i : ZMod m)) := by
    refine ⟨coordinateBits i, fun j => ?_, fun t => ?_⟩
    · exact (Finset.card_singleton _).le
    · have he : (coordinateBits i).weight t = blockWeight t i := by
        change Nat.card {j : Fin (m-1) // (i,j) ∈ t} = _
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rfl
      rw [he]
  exact (represents_const (ι := Bits m n) (u i)).add h

theorem degree_add {m n : ℕ} [NeZero m] (f g : RingFunction m n) :
    degree (f+g) ≤ max (degree f) (degree g) :=
  degree_le fun u => (degree_spec f u).add (degree_spec g u)

theorem degree_mul {m n : ℕ} [NeZero m] (f g : RingFunction m n) :
    degree (f*g) ≤ degree f + degree g :=
  degree_le fun u => (degree_spec f u).mul (degree_spec g u)

theorem degree_local {m n : ℕ} [NeZero m] (f : RingFunction m n) (s : Finset (Fin n))
    (hf : ∀ x y : Point m n, (∀ i ∈ s, x i = y i) → f x = f y) :
    degree f ≤ (m-1)*s.card := degree_le (anchored_local_bound f s hf)

theorem degree_no_singleton {p a n : ℕ} (hp : p.Prime) (ha : 0 < a)
    [NeZero (p^a)] (k : ℕ) (fs : Fin k → RingFunction (p^a) n)
    (hd : (∑ i, degree (fs i)) < n) :
    ¬ ∃! x : Point (p^a) n, ∀ i, fs i x = 0 := by
  rintro ⟨u, hu, huniq⟩
  have hzero (x : Finset (Bits (p^a) n)) :
      (∀ i, fs i (expand u x) = 0) ↔ x = ∅ := by
    constructor
    · intro h
      exact (expand_eq_anchor_iff u x).mp (huniq _ h)
    · rintro rfl
      rw [expand_empty]
      exact hu
  have hb := boolean_system_bound hp (fun i t => fs i (expand u t)) (fun i => degree (fs i))
    (fun i => degree_spec _ u) hzero
  have hcard : Fintype.card (Bits (p^a) n) = n * (p^a-1) := by simp [Bits]
  rw [hcard, Nat.mul_comm n] at hb
  have hpw : 1 < p^a := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt ha)
  exact (Nat.mul_lt_mul_of_pos_left hd (by omega : 0 < p^a-1)).not_ge hb

end
end MO259173.Positive

namespace MO259173.Positive
open MO259173.Registration

theorem admissible_prime_power (p a n : ℕ) (hp : p.Prime) :
    ∃ d : RingFunction (p^(a+1)) n → ℕ, Admissible d := by
  let _ : NeZero (p^(a+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨degree, ?_, degree_add, degree_mul, degree_local,
    degree_no_singleton hp (Nat.zero_lt_succ a)⟩
  intro P
  apply degree_le
  intro u
  exact represents_polynomial (fun i t => expand u t i) (represents_coordinate u) P

/-- Classification for every modulus at least two and every arity, for all
residue-valued functions and the exact four proposed degree constraints. -/
theorem full_classification : Classification := by
  intro m hm
  constructor
  · exact MO259173.Negative.prime_power_of_admissible hm
  · rintro ⟨p,a,hp,rfl⟩ n
    exact admissible_prime_power p a n hp

end MO259173.Positive
