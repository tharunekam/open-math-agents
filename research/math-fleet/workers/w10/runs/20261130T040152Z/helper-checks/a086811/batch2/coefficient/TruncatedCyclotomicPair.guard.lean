/- Append this fragment directly after the exact source file. -/

universe u

namespace OMA.Research.A086811.Truncated.Guards

theorem coeffEqThrough_mul {R : Type u} [Semiring R] {n : ℕ}
    {f g f' g' : Polynomial R}
    (hff' : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n f f')
    (hgg' : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n g g') :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (f * g) (f' * g') :=
  @_root_.OMA.Research.A086811.Truncated.CoeffEqThrough.mul
    R _ n f g f' g' hff' hgg'

theorem coeffEqThrough_inverse_unique {R : Type u} [Semiring R] {n : ℕ}
    {a b c : Polynomial R}
    (hba : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (b * a) 1)
    (hac : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (a * c) 1) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n b c :=
  @_root_.OMA.Research.A086811.Truncated.CoeffEqThrough.inverse_unique
    R _ n a b c hba hac

theorem coeffEqThrough_reciprocal_pair_sum {R : Type u} [CommSemiring R] {n : ℕ}
    {a b c d : Polynomial R}
    (hab : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (a * b) 1)
    (hac : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (a * c) 1)
    (hbd : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (b * d) 1) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (a + c) (b + d) :=
  @_root_.OMA.Research.A086811.Truncated.CoeffEqThrough.reciprocal_pair_sum
    R _ n a b c d hab hac hbd

theorem expand_gap {R : Type u} [CommSemiring R] {n p m : ℕ}
    {f : Polynomial R} (hp : 0 < p) (hzero : f.coeff 0 = 1)
    (hgap : ∀ k : ℕ, 0 < k → k < m → f.coeff k = 0)
    (hn : n < m * p) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n
      (Polynomial.expand R p f) 1 :=
  @_root_.OMA.Research.A086811.Truncated.expand_coeffEqThrough_one_of_gap
    R _ n p m f hp hzero hgap hn

theorem expand_linear_zero {R : Type u} [CommSemiring R] {n p : ℕ}
    {f : Polynomial R} (hp : 0 < p) (hzero : f.coeff 0 = 1)
    (hone : f.coeff 1 = 0) (hn : n < 2 * p) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n
      (Polynomial.expand R p f) 1 :=
  @_root_.OMA.Research.A086811.Truncated.expand_coeffEqThrough_one_of_linear_zero
    R _ n p f hp hzero hone hn

theorem cyclotomic_linear_zero {R : Type u} [CommRing R] {d : ℕ}
    (hd : 4 ∣ d) : (Polynomial.cyclotomic d R).coeff 1 = 0 :=
  @_root_.OMA.Research.A086811.Truncated.cyclotomic_coeff_one_eq_zero_of_four_dvd
    R _ d hd

theorem cyclotomic_pair_through {R : Type u} [CommRing R] {n d ell q : ℕ}
    (hd : 1 < d) (hfour : 4 ∣ d)
    (hell : Nat.Prime ell) (hq : Nat.Prime q)
    (helld : ¬ ell ∣ d) (hqdell : ¬ q ∣ d * ell)
    (hnell : n < 2 * ell) (hnq : n < q) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n
      (Polynomial.cyclotomic d R + Polynomial.cyclotomic (d * q) R)
      (Polynomial.cyclotomic (d * ell) R + Polynomial.cyclotomic (d * ell * q) R) :=
  @_root_.OMA.Research.A086811.Truncated.cyclotomic_pair_coeffEqThrough
    R _ n d ell q hd hfour hell hq helld hqdell hnell hnq

theorem cyclotomic_pair_coeff {R : Type u} [CommRing R] {n d ell q : ℕ}
    (hd : 1 < d) (hfour : 4 ∣ d)
    (hell : Nat.Prime ell) (hq : Nat.Prime q)
    (helld : ¬ ell ∣ d) (hqdell : ¬ q ∣ d * ell)
    (hnell : n < 2 * ell) (hnq : n < q) :
    (Polynomial.cyclotomic d R).coeff n + (Polynomial.cyclotomic (d * q) R).coeff n =
      (Polynomial.cyclotomic (d * ell) R).coeff n +
        (Polynomial.cyclotomic (d * ell * q) R).coeff n :=
  @_root_.OMA.Research.A086811.Truncated.cyclotomic_pair_coeff_eq
    R _ n d ell q hd hfour hell hq helld hqdell hnell hnq

end OMA.Research.A086811.Truncated.Guards
