-- Append this suffix to an isolated copy of the unchanged source, not to the canonical artifact.
-- Proposed root-qualified guards; not compiled in this environment.
open Filter Finset
example (C k : ℕ) :
    let R := C + 20
    let m := k + R
    12*m^2 + 27*m + m*(2*k^2 + C*(k+1)) ≤ 2*m^3 :=
  _root_.Hourly1160.budget C k

example {k R n : ℕ} (hk : 2*R ≤ k)
    (hn : 0 < n) (hlt : n < 2^(k+R)) (hnot : ¬ 2^k ∣ n)
    {p a : ℕ} (hp : p.Prime) (ha : p^a ∣ n) : a ≤ k :=
  _root_.Hourly1160.prime_power_deficit hk hn hlt hnot hp ha

example (f : ℕ → ℕ) (C : ℕ)
    (upper : ∀ n d : ℕ, 0 < n →
      (∀ p a : ℕ, p.Prime → p^a ∣ n → a ≤ d) →
      f n ^ 27 ≤ n ^ (2*d^2 + C*(d+1)))
    (lower : ∀ m : ℕ, 3 ≤ m →
      2^(2*m^3) ≤ f (2^m)^27 * 2^(12*m^2)) :
    ∃ R : ℕ, 0 < R ∧ ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ico 1 (2^(k+R)),
      ¬ 2^k ∣ n → 2^(k+R) * f n ≤ f (2^(k+R)) :=
  _root_.Hourly1160.largeDeficit_from_uniform f C upper lower

#print axioms _root_.Hourly1160.budget
#print axioms _root_.Hourly1160.prime_power_deficit
#print axioms _root_.Hourly1160.largeDeficit_from_uniform
