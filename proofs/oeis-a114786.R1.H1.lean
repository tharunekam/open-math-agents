import OMAReductions.R_oeis_a114786_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
Finite A114786 H1: the exact 97 registered indices 4 through 100.
Original statement: @niclorusso; retained definitions and one-based indexing.
Each decimal prefix is a positive witness. Recursive Lucas certificates
prove primality; no claim for the unbounded H2 or least-prefix minimality.
-/
namespace A114786Finite

open OMA.S_oeis_a114786

/-
Lucas certificates over a listed factorization, using the project's pinned Mathlib API.
Every prime divisor of the product is one of the listed prime bases.
-/
private theorem prime_mem_factorization (q : ℕ) (hq : q.Prime)
    (fs : List (ℕ × ℕ))
    (hfs : ∀ f ∈ fs, Nat.Prime f.1)
    (hdiv : q ∣ (fs.map (fun f => f.1 ^ f.2)).prod) :
    ∃ f ∈ fs, q = f.1 := by
  revert hfs hdiv
  induction fs with
  | nil =>
      intro _ hdiv
      simp only [List.map_nil, List.prod_nil] at hdiv
      exact (hq.not_dvd_one hdiv).elim
  | cons f fs ih =>
      intro hfs hdiv
      simp only [List.map_cons, List.prod_cons] at hdiv
      rcases hq.dvd_mul.mp hdiv with hhead | htail
      · refine ⟨f, List.mem_cons_self, ?_⟩
        exact (Nat.prime_dvd_prime_iff_eq hq (hfs f List.mem_cons_self)).mp
          (hq.dvd_of_dvd_pow hhead)
      · obtain ⟨g, hg, heq⟩ := ih
          (fun g hg => hfs g (List.mem_cons_of_mem f hg)) htail
        exact ⟨g, List.mem_cons_of_mem f hg, heq⟩

private theorem prime_of_factorization (p a : ℕ) (fs : List (ℕ × ℕ))
    (hfs : ∀ f ∈ fs, Nat.Prime f.1)
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hpow : (a : ZMod p) ^ (p - 1) = 1)
    (hsub : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) :
    Nat.Prime p := by
  apply lucas_primality p (a : ZMod p) hpow
  intro q hq hqd
  rw [← hprod] at hqd
  obtain ⟨f, hf, heq⟩ := prime_mem_factorization q hq fs hfs hqd
  rw [heq]
  exact hsub f hf

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1031 : Nat.Prime 1031 := by
  refine prime_of_factorization 1031 14
    [(2, 1), (5, 1), (103, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1039 : Nat.Prime 1039 := by
  refine prime_of_factorization 1039 3
    [(2, 1), (3, 1), (173, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1049 : Nat.Prime 1049 := by
  refine prime_of_factorization 1049 3
    [(2, 3), (131, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1051 : Nat.Prime 1051 := by
  refine prime_of_factorization 1051 7
    [(2, 1), (3, 1), (5, 2), (7, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1087 : Nat.Prime 1087 := by
  refine prime_of_factorization 1087 3
    [(2, 1), (3, 1), (181, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1091 : Nat.Prime 1091 := by
  refine prime_of_factorization 1091 2
    [(2, 1), (5, 1), (109, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1093 : Nat.Prime 1093 := by
  refine prime_of_factorization 1093 5
    [(2, 2), (3, 1), (7, 1), (13, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1123 : Nat.Prime 1123 := by
  refine prime_of_factorization 1123 2
    [(2, 1), (3, 1), (11, 1), (17, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1181 : Nat.Prime 1181 := by
  refine prime_of_factorization 1181 7
    [(2, 2), (5, 1), (59, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1187 : Nat.Prime 1187 := by
  refine prime_of_factorization 1187 2
    [(2, 1), (593, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1193 : Nat.Prime 1193 := by
  refine prime_of_factorization 1193 3
    [(2, 3), (149, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1229 : Nat.Prime 1229 := by
  refine prime_of_factorization 1229 2
    [(2, 2), (307, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1361 : Nat.Prime 1361 := by
  refine prime_of_factorization 1361 3
    [(2, 4), (5, 1), (17, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1367 : Nat.Prime 1367 := by
  refine prime_of_factorization 1367 5
    [(2, 1), (683, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1429 : Nat.Prime 1429 := by
  refine prime_of_factorization 1429 6
    [(2, 2), (3, 1), (7, 1), (17, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1471 : Nat.Prime 1471 := by
  refine prime_of_factorization 1471 6
    [(2, 1), (3, 1), (5, 1), (7, 2)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1481 : Nat.Prime 1481 := by
  refine prime_of_factorization 1481 3
    [(2, 3), (5, 1), (37, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1483 : Nat.Prime 1483 := by
  refine prime_of_factorization 1483 2
    [(2, 1), (3, 1), (13, 1), (19, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1489 : Nat.Prime 1489 := by
  refine prime_of_factorization 1489 14
    [(2, 4), (3, 1), (31, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1601 : Nat.Prime 1601 := by
  refine prime_of_factorization 1601 3
    [(2, 6), (5, 2)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1867 : Nat.Prime 1867 := by
  refine prime_of_factorization 1867 2
    [(2, 1), (3, 1), (311, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1997 : Nat.Prime 1997 := by
  refine prime_of_factorization 1997 2
    [(2, 2), (499, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2063 : Nat.Prime 2063 := by
  refine prime_of_factorization 2063 5
    [(2, 1), (1031, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_1031
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2069 : Nat.Prime 2069 := by
  refine prime_of_factorization 2069 2
    [(2, 2), (11, 1), (47, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2141 : Nat.Prime 2141 := by
  refine prime_of_factorization 2141 2
    [(2, 2), (5, 1), (107, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2153 : Nat.Prime 2153 := by
  refine prime_of_factorization 2153 3
    [(2, 3), (269, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2393 : Nat.Prime 2393 := by
  refine prime_of_factorization 2393 3
    [(2, 3), (13, 1), (23, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2459 : Nat.Prime 2459 := by
  refine prime_of_factorization 2459 2
    [(2, 1), (1229, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_1229
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2621 : Nat.Prime 2621 := by
  refine prime_of_factorization 2621 2
    [(2, 2), (5, 1), (131, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2647 : Nat.Prime 2647 := by
  refine prime_of_factorization 2647 3
    [(2, 1), (3, 3), (7, 2)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2677 : Nat.Prime 2677 := by
  refine prime_of_factorization 2677 2
    [(2, 2), (3, 1), (223, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2693 : Nat.Prime 2693 := by
  refine prime_of_factorization 2693 2
    [(2, 2), (673, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2741 : Nat.Prime 2741 := by
  refine prime_of_factorization 2741 2
    [(2, 2), (5, 1), (137, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3181 : Nat.Prime 3181 := by
  refine prime_of_factorization 3181 7
    [(2, 2), (3, 1), (5, 1), (53, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3259 : Nat.Prime 3259 := by
  refine prime_of_factorization 3259 3
    [(2, 1), (3, 2), (181, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3313 : Nat.Prime 3313 := by
  refine prime_of_factorization 3313 10
    [(2, 4), (3, 2), (23, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3329 : Nat.Prime 3329 := by
  refine prime_of_factorization 3329 3
    [(2, 8), (13, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3581 : Nat.Prime 3581 := by
  refine prime_of_factorization 3581 2
    [(2, 2), (5, 1), (179, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3631 : Nat.Prime 3631 := by
  refine prime_of_factorization 3631 15
    [(2, 1), (3, 1), (5, 1), (11, 2)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3673 : Nat.Prime 3673 := by
  refine prime_of_factorization 3673 5
    [(2, 3), (3, 3), (17, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3691 : Nat.Prime 3691 := by
  refine prime_of_factorization 3691 2
    [(2, 1), (3, 2), (5, 1), (41, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3851 : Nat.Prime 3851 := by
  refine prime_of_factorization 3851 2
    [(2, 1), (5, 2), (7, 1), (11, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3889 : Nat.Prime 3889 := by
  refine prime_of_factorization 3889 11
    [(2, 4), (3, 5)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4003 : Nat.Prime 4003 := by
  refine prime_of_factorization 4003 2
    [(2, 1), (3, 1), (23, 1), (29, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4127 : Nat.Prime 4127 := by
  refine prime_of_factorization 4127 5
    [(2, 1), (2063, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_2063
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4139 : Nat.Prime 4139 := by
  refine prime_of_factorization 4139 2
    [(2, 1), (2069, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_2069
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4157 : Nat.Prime 4157 := by
  refine prime_of_factorization 4157 2
    [(2, 2), (1039, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_1039
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4211 : Nat.Prime 4211 := by
  refine prime_of_factorization 4211 6
    [(2, 1), (5, 1), (421, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4229 : Nat.Prime 4229 := by
  refine prime_of_factorization 4229 2
    [(2, 2), (7, 1), (151, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4241 : Nat.Prime 4241 := by
  refine prime_of_factorization 4241 3
    [(2, 4), (5, 1), (53, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4271 : Nat.Prime 4271 := by
  refine prime_of_factorization 4271 7
    [(2, 1), (5, 1), (7, 1), (61, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4283 : Nat.Prime 4283 := by
  refine prime_of_factorization 4283 2
    [(2, 1), (2141, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_2141
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4337 : Nat.Prime 4337 := by
  refine prime_of_factorization 4337 3
    [(2, 4), (271, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4349 : Nat.Prime 4349 := by
  refine prime_of_factorization 4349 2
    [(2, 2), (1087, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_1087
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4373 : Nat.Prime 4373 := by
  refine prime_of_factorization 4373 2
    [(2, 2), (1093, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_1093
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4397 : Nat.Prime 4397 := by
  refine prime_of_factorization 4397 2
    [(2, 2), (7, 1), (157, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4409 : Nat.Prime 4409 := by
  refine prime_of_factorization 4409 3
    [(2, 3), (19, 1), (29, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4421 : Nat.Prime 4421 := by
  refine prime_of_factorization 4421 3
    [(2, 2), (5, 1), (13, 1), (17, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4423 : Nat.Prime 4423 := by
  refine prime_of_factorization 4423 3
    [(2, 1), (3, 1), (11, 1), (67, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4441 : Nat.Prime 4441 := by
  refine prime_of_factorization 4441 21
    [(2, 3), (3, 1), (5, 1), (37, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4447 : Nat.Prime 4447 := by
  refine prime_of_factorization 4447 3
    [(2, 1), (3, 2), (13, 1), (19, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4457 : Nat.Prime 4457 := by
  refine prime_of_factorization 4457 3
    [(2, 3), (557, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4463 : Nat.Prime 4463 := by
  refine prime_of_factorization 4463 5
    [(2, 1), (23, 1), (97, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4481 : Nat.Prime 4481 := by
  refine prime_of_factorization 4481 3
    [(2, 7), (5, 1), (7, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4483 : Nat.Prime 4483 := by
  refine prime_of_factorization 4483 2
    [(2, 1), (3, 3), (83, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4493 : Nat.Prime 4493 := by
  refine prime_of_factorization 4493 2
    [(2, 2), (1123, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_1123
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4523 : Nat.Prime 4523 := by
  refine prime_of_factorization 4523 5
    [(2, 1), (7, 1), (17, 1), (19, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_5279 : Nat.Prime 5279 := by
  refine prime_of_factorization 5279 7
    [(2, 1), (7, 1), (13, 1), (29, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_5387 : Nat.Prime 5387 := by
  refine prime_of_factorization 5387 2
    [(2, 1), (2693, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_2693
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_5503 : Nat.Prime 5503 := by
  refine prime_of_factorization 5503 3
    [(2, 1), (3, 1), (7, 1), (131, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_5869 : Nat.Prime 5869 := by
  refine prime_of_factorization 5869 2
    [(2, 2), (3, 2), (163, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_6277 : Nat.Prime 6277 := by
  refine prime_of_factorization 6277 2
    [(2, 2), (3, 1), (523, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_6659 : Nat.Prime 6659 := by
  refine prime_of_factorization 6659 2
    [(2, 1), (3329, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_3329
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_6689 : Nat.Prime 6689 := by
  refine prime_of_factorization 6689 3
    [(2, 5), (11, 1), (19, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_6823 : Nat.Prime 6823 := by
  refine prime_of_factorization 6823 3
    [(2, 1), (3, 2), (379, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_7937 : Nat.Prime 7937 := by
  refine prime_of_factorization 7937 3
    [(2, 8), (31, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_8123 : Nat.Prime 8123 := by
  refine prime_of_factorization 8123 2
    [(2, 1), (31, 1), (131, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_8429 : Nat.Prime 8429 := by
  refine prime_of_factorization 8429 2
    [(2, 2), (7, 2), (43, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_8867 : Nat.Prime 8867 := by
  refine prime_of_factorization 8867 2
    [(2, 1), (11, 1), (13, 1), (31, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_9277 : Nat.Prime 9277 := by
  refine prime_of_factorization 9277 5
    [(2, 2), (3, 1), (773, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_9341 : Nat.Prime 9341 := by
  refine prime_of_factorization 9341 2
    [(2, 2), (5, 1), (467, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_10709 : Nat.Prime 10709 := by
  refine prime_of_factorization 10709 2
    [(2, 2), (2677, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_2677
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_10831 : Nat.Prime 10831 := by
  refine prime_of_factorization 10831 7
    [(2, 1), (3, 1), (5, 1), (19, 2)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_11113 : Nat.Prime 11113 := by
  refine prime_of_factorization 11113 13
    [(2, 3), (3, 1), (463, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_11197 : Nat.Prime 11197 := by
  refine prime_of_factorization 11197 2
    [(2, 2), (3, 2), (311, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_12041 : Nat.Prime 12041 := by
  refine prime_of_factorization 12041 3
    [(2, 3), (5, 1), (7, 1), (43, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_12401 : Nat.Prime 12401 := by
  refine prime_of_factorization 12401 3
    [(2, 4), (5, 2), (31, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_15727 : Nat.Prime 15727 := by
  refine prime_of_factorization 15727 3
    [(2, 1), (3, 1), (2621, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_2621
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_16103 : Nat.Prime 16103 := by
  refine prime_of_factorization 16103 5
    [(2, 1), (83, 1), (97, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_19087 : Nat.Prime 19087 := by
  refine prime_of_factorization 19087 19
    [(2, 1), (3, 1), (3181, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_3181
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_21419 : Nat.Prime 21419 := by
  refine prime_of_factorization 21419 2
    [(2, 1), (10709, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_10709
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_21601 : Nat.Prime 21601 := by
  refine prime_of_factorization 21601 7
    [(2, 5), (3, 3), (5, 2)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_21727 : Nat.Prime 21727 := by
  refine prime_of_factorization 21727 3
    [(2, 1), (3, 2), (17, 1), (71, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_22777 : Nat.Prime 22777 := by
  refine prime_of_factorization 22777 7
    [(2, 3), (3, 1), (13, 1), (73, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_22877 : Nat.Prime 22877 := by
  refine prime_of_factorization 22877 2
    [(2, 2), (7, 1), (19, 1), (43, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_31253 : Nat.Prime 31253 := by
  refine prime_of_factorization 31253 2
    [(2, 2), (13, 1), (601, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44059 : Nat.Prime 44059 := by
  refine prime_of_factorization 44059 2
    [(2, 1), (3, 1), (7, 1), (1049, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1049
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44101 : Nat.Prime 44101 := by
  refine prime_of_factorization 44101 6
    [(2, 2), (3, 2), (5, 2), (7, 2)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44131 : Nat.Prime 44131 := by
  refine prime_of_factorization 44131 2
    [(2, 1), (3, 1), (5, 1), (1471, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1471
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44179 : Nat.Prime 44179 := by
  refine prime_of_factorization 44179 2
    [(2, 1), (3, 1), (37, 1), (199, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44257 : Nat.Prime 44257 := by
  refine prime_of_factorization 44257 5
    [(2, 5), (3, 1), (461, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44263 : Nat.Prime 44263 := by
  refine prime_of_factorization 44263 3
    [(2, 1), (3, 2), (2459, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_2459
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44269 : Nat.Prime 44269 := by
  refine prime_of_factorization 44269 2
    [(2, 2), (3, 1), (7, 1), (17, 1), (31, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44281 : Nat.Prime 44281 := by
  refine prime_of_factorization 44281 7
    [(2, 3), (3, 3), (5, 1), (41, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44293 : Nat.Prime 44293 := by
  refine prime_of_factorization 44293 2
    [(2, 2), (3, 1), (3691, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_3691
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44383 : Nat.Prime 44383 := by
  refine prime_of_factorization 44383 3
    [(2, 1), (3, 1), (13, 1), (569, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44389 : Nat.Prime 44389 := by
  refine prime_of_factorization 44389 2
    [(2, 2), (3, 4), (137, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44417 : Nat.Prime 44417 := by
  refine prime_of_factorization 44417 3
    [(2, 7), (347, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44449 : Nat.Prime 44449 := by
  refine prime_of_factorization 44449 13
    [(2, 5), (3, 1), (463, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44453 : Nat.Prime 44453 := by
  refine prime_of_factorization 44453 2
    [(2, 2), (11113, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_11113
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44491 : Nat.Prime 44491 := by
  refine prime_of_factorization 44491 13
    [(2, 1), (3, 1), (5, 1), (1483, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1483
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44497 : Nat.Prime 44497 := by
  refine prime_of_factorization 44497 5
    [(2, 4), (3, 3), (103, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44839 : Nat.Prime 44839 := by
  refine prime_of_factorization 44839 6
    [(2, 1), (3, 2), (47, 1), (53, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_47501 : Nat.Prime 47501 := by
  refine prime_of_factorization 47501 3
    [(2, 2), (5, 4), (19, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_58913 : Nat.Prime 58913 := by
  refine prime_of_factorization 58913 3
    [(2, 5), (7, 1), (263, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_62081 : Nat.Prime 62081 := by
  refine prime_of_factorization 62081 6
    [(2, 7), (5, 1), (97, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_62507 : Nat.Prime 62507 := by
  refine prime_of_factorization 62507 2
    [(2, 1), (31253, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_31253
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_62903 : Nat.Prime 62903 := by
  refine prime_of_factorization 62903 5
    [(2, 1), (7, 1), (4493, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_4493
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_63853 : Nat.Prime 63853 := by
  refine prime_of_factorization 63853 2
    [(2, 2), (3, 1), (17, 1), (313, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_64591 : Nat.Prime 64591 := by
  refine prime_of_factorization 64591 3
    [(2, 1), (3, 1), (5, 1), (2153, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_2153
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_66137 : Nat.Prime 66137 := by
  refine prime_of_factorization 66137 3
    [(2, 3), (7, 1), (1181, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_1181
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_70937 : Nat.Prime 70937 := by
  refine prime_of_factorization 70937 3
    [(2, 3), (8867, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_8867
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_74051 : Nat.Prime 74051 := by
  refine prime_of_factorization 74051 6
    [(2, 1), (5, 2), (1481, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_1481
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_74821 : Nat.Prime 74821 := by
  refine prime_of_factorization 74821 6
    [(2, 2), (3, 1), (5, 1), (29, 1), (43, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_95003 : Nat.Prime 95003 := by
  refine prime_of_factorization 95003 2
    [(2, 1), (47501, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_47501
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_111043 : Nat.Prime 111043 := by
  refine prime_of_factorization 111043 2
    [(2, 1), (3, 2), (31, 1), (199, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_116959 : Nat.Prime 116959 := by
  refine prime_of_factorization 116959 3
    [(2, 1), (3, 1), (101, 1), (193, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_134639 : Nat.Prime 134639 := by
  refine prime_of_factorization 134639 13
    [(2, 1), (7, 1), (59, 1), (163, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_166987 : Nat.Prime 166987 := by
  refine prime_of_factorization 166987 3
    [(2, 1), (3, 2), (9277, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_9277
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_174703 : Nat.Prime 174703 := by
  refine prime_of_factorization 174703 3
    [(2, 1), (3, 1), (11, 1), (2647, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_2647
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_176237 : Nat.Prime 176237 := by
  refine prime_of_factorization 176237 2
    [(2, 2), (44059, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_44059
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_180907 : Nat.Prime 180907 := by
  refine prime_of_factorization 180907 12
    [(2, 1), (3, 1), (11, 1), (2741, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_2741
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_217681 : Nat.Prime 217681 := by
  refine prime_of_factorization 217681 22
    [(2, 4), (3, 1), (5, 1), (907, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_224449 : Nat.Prime 224449 := by
  refine prime_of_factorization 224449 19
    [(2, 6), (3, 1), (7, 1), (167, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_224467 : Nat.Prime 224467 := by
  refine prime_of_factorization 224467 2
    [(2, 1), (3, 1), (11, 1), (19, 1), (179, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_232207 : Nat.Prime 232207 := by
  refine prime_of_factorization 232207 3
    [(2, 1), (3, 1), (13, 2), (229, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_248021 : Nat.Prime 248021 := by
  refine prime_of_factorization 248021 2
    [(2, 2), (5, 1), (12401, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_12401
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_259213 : Nat.Prime 259213 := by
  refine prime_of_factorization 259213 2
    [(2, 2), (3, 1), (21601, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_21601
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_269351 : Nat.Prime 269351 := by
  refine prime_of_factorization 269351 11
    [(2, 1), (5, 2), (5387, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_5387
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_277493 : Nat.Prime 277493 := by
  refine prime_of_factorization 277493 2
    [(2, 2), (173, 1), (401, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_311533 : Nat.Prime 311533 := by
  refine prime_of_factorization 311533 23
    [(2, 2), (3, 1), (13, 1), (1997, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1997
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_375043 : Nat.Prime 375043 := by
  refine prime_of_factorization 375043 3
    [(2, 1), (3, 1), (62507, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_62507
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_403369 : Nat.Prime 403369 := by
  refine prime_of_factorization 403369 11
    [(2, 3), (3, 1), (7, 5)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444109 : Nat.Prime 444109 := by
  refine prime_of_factorization 444109 10
    [(2, 2), (3, 1), (7, 1), (17, 1), (311, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444113 : Nat.Prime 444113 := by
  refine prime_of_factorization 444113 3
    [(2, 4), (41, 1), (677, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444151 : Nat.Prime 444151 := by
  refine prime_of_factorization 444151 3
    [(2, 1), (3, 3), (5, 2), (7, 1), (47, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444167 : Nat.Prime 444167 := by
  refine prime_of_factorization 444167 5
    [(2, 1), (337, 1), (659, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444173 : Nat.Prime 444173 := by
  refine prime_of_factorization 444173 2
    [(2, 2), (111043, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_111043
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444181 : Nat.Prime 444181 := by
  refine prime_of_factorization 444181 2
    [(2, 2), (3, 1), (5, 1), (11, 1), (673, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444307 : Nat.Prime 444307 := by
  refine prime_of_factorization 444307 3
    [(2, 1), (3, 1), (74051, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_74051
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444347 : Nat.Prime 444347 := by
  refine prime_of_factorization 444347 2
    [(2, 1), (7, 1), (17, 1), (1867, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1867
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444401 : Nat.Prime 444401 := by
  refine prime_of_factorization 444401 3
    [(2, 4), (5, 2), (11, 1), (101, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444443 : Nat.Prime 444443 := by
  refine prime_of_factorization 444443 2
    [(2, 1), (359, 1), (619, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444461 : Nat.Prime 444461 := by
  refine prime_of_factorization 444461 2
    [(2, 2), (5, 1), (71, 1), (313, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444473 : Nat.Prime 444473 := by
  refine prime_of_factorization 444473 3
    [(2, 3), (7, 1), (7937, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_7937
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444487 : Nat.Prime 444487 := by
  refine prime_of_factorization 444487 3
    [(2, 1), (3, 1), (7, 1), (19, 1), (557, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_448927 : Nat.Prime 448927 := by
  refine prime_of_factorization 448927 3
    [(2, 1), (3, 1), (74821, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_74821
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_466033 : Nat.Prime 466033 := by
  refine prime_of_factorization 466033 5
    [(2, 4), (3, 1), (7, 1), (19, 1), (73, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_469823 : Nat.Prime 469823 := by
  refine prime_of_factorization 469823 5
    [(2, 1), (61, 1), (3851, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_3851
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_505051 : Nat.Prime 505051 := by
  refine prime_of_factorization 505051 2
    [(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (37, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_529097 : Nat.Prime 529097 := by
  refine prime_of_factorization 529097 3
    [(2, 3), (66137, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_66137
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_660067 : Nat.Prime 660067 := by
  refine prime_of_factorization 660067 2
    [(2, 1), (3, 1), (11, 1), (73, 1), (137, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_682333 : Nat.Prime 682333 := by
  refine prime_of_factorization 682333 5
    [(2, 2), (3, 1), (7, 1), (8123, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_8123
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_963173 : Nat.Prime 963173 := by
  refine prime_of_factorization 963173 3
    [(2, 2), (7, 1), (41, 1), (839, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_981199 : Nat.Prime 981199 := by
  refine prime_of_factorization 981199 3
    [(2, 1), (3, 2), (19, 2), (151, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1169591 : Nat.Prime 1169591 := by
  refine prime_of_factorization 1169591 11
    [(2, 1), (5, 1), (116959, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_116959
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1306087 : Nat.Prime 1306087 := by
  refine prime_of_factorization 1306087 3
    [(2, 1), (3, 1), (217681, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_217681
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1481477 : Nat.Prime 1481477 := by
  refine prime_of_factorization 1481477 3
    [(2, 2), (23, 1), (16103, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_16103
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2249141 : Nat.Prime 2249141 := by
  refine prime_of_factorization 2249141 2
    [(2, 2), (5, 1), (107, 1), (1051, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1051
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2306587 : Nat.Prime 2306587 := by
  refine prime_of_factorization 2306587 3
    [(2, 1), (3, 1), (31, 1), (12401, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_12401
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2321159 : Nat.Prime 2321159 := by
  refine prime_of_factorization 2321159 7
    [(2, 1), (7, 1), (37, 1), (4481, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_4481
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2543621 : Nat.Prime 2543621 := by
  refine prime_of_factorization 2543621 2
    [(2, 2), (5, 1), (89, 1), (1429, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1429
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2544343 : Nat.Prime 2544343 := by
  refine prime_of_factorization 2544343 3
    [(2, 1), (3, 1), (37, 1), (73, 1), (157, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4444331 : Nat.Prime 4444331 := by
  refine prime_of_factorization 4444331 2
    [(2, 1), (5, 1), (11, 2), (3673, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_3673
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4444471 : Nat.Prime 4444471 := by
  refine prime_of_factorization 4444471 6
    [(2, 1), (3, 5), (5, 1), (31, 1), (59, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4498283 : Nat.Prime 4498283 := by
  refine prime_of_factorization 4498283 2
    [(2, 1), (2249141, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_2249141
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_6433103 : Nat.Prime 6433103 := by
  refine prime_of_factorization 6433103 5
    [(2, 1), (13, 1), (181, 1), (1367, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1367
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_7331537 : Nat.Prime 7331537 := by
  refine prime_of_factorization 7331537 3
    [(2, 4), (73, 1), (6277, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_6277
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_8996567 : Nat.Prime 8996567 := by
  refine prime_of_factorization 8996567 5
    [(2, 1), (4498283, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_4498283
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_9001033 : Nat.Prime 9001033 := by
  refine prime_of_factorization 9001033 5
    [(2, 3), (3, 1), (375043, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_375043
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_10492607 : Nat.Prime 10492607 := by
  refine prime_of_factorization 10492607 5
    [(2, 1), (29, 1), (180907, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_180907
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_13637947 : Nat.Prime 13637947 := by
  refine prime_of_factorization 13637947 2
    [(2, 1), (3, 1), (7, 1), (29, 1), (11197, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_11197
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_15873007 : Nat.Prime 15873007 := by
  refine prime_of_factorization 15873007 3
    [(2, 1), (3, 1), (59, 1), (44839, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_44839
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_17202259 : Nat.Prime 17202259 := by
  refine prime_of_factorization 17202259 2
    [(2, 1), (3, 2), (19, 1), (179, 1), (281, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_18569273 : Nat.Prime 18569273 := by
  refine prime_of_factorization 18569273 3
    [(2, 3), (2321159, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_2321159
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_21783197 : Nat.Prime 21783197 := by
  refine prime_of_factorization 21783197 2
    [(2, 2), (19, 1), (443, 1), (647, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_24691339 : Nat.Prime 24691339 := by
  refine prime_of_factorization 24691339 2
    [(2, 1), (3, 3), (7, 1), (83, 1), (787, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_25870109 : Nat.Prime 25870109 := by
  refine prime_of_factorization 25870109 3
    [(2, 2), (11, 1), (397, 1), (1481, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1481
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_31387319 : Nat.Prime 31387319 := by
  refine prime_of_factorization 31387319 13
    [(2, 1), (23, 1), (682333, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_682333
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_35315257 : Nat.Prime 35315257 := by
  refine prime_of_factorization 35315257 7
    [(2, 3), (3, 1), (17, 1), (101, 1), (857, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_37388233 : Nat.Prime 37388233 := by
  refine prime_of_factorization 37388233 10
    [(2, 3), (3, 2), (7, 1), (31, 1), (2393, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_2393
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444149 : Nat.Prime 44444149 := by
  refine prime_of_factorization 44444149 2
    [(2, 2), (3, 1), (7, 1), (529097, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_529097
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444311 : Nat.Prime 44444311 := by
  refine prime_of_factorization 44444311 3
    [(2, 1), (3, 1), (5, 1), (1481477, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1481477
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444317 : Nat.Prime 44444317 := by
  refine prime_of_factorization 44444317 6
    [(2, 2), (3, 1), (7, 1), (53, 1), (67, 1), (149, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444459 : Nat.Prime 44444459 := by
  refine prime_of_factorization 44444459 2
    [(2, 1), (19, 1), (1169591, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_1169591
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444467 : Nat.Prime 44444467 := by
  refine prime_of_factorization 44444467 3
    [(2, 1), (3, 2), (11, 1), (224467, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_224467
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444479 : Nat.Prime 44444479 := by
  refine prime_of_factorization 44444479 15
    [(2, 1), (3, 1), (13, 1), (61, 1), (9341, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_9341
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444489 : Nat.Prime 44444489 := by
  refine prime_of_factorization 44444489 3
    [(2, 3), (11, 1), (505051, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_505051
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444503 : Nat.Prime 44444503 := by
  refine prime_of_factorization 44444503 3
    [(2, 1), (3, 2), (157, 1), (15727, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_15727
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_47586263 : Nat.Prime 47586263 := by
  refine prime_of_factorization 47586263 5
    [(2, 1), (53, 1), (448927, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_448927
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_52081507 : Nat.Prime 52081507 := by
  refine prime_of_factorization 52081507 2
    [(2, 1), (3, 2), (17, 1), (29, 1), (5869, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_5869
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_54551789 : Nat.Prime 54551789 := by
  refine prime_of_factorization 54551789 2
    [(2, 2), (13637947, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_13637947
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_62774639 : Nat.Prime 62774639 := by
  refine prime_of_factorization 62774639 7
    [(2, 1), (31387319, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_31387319
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_111111109 : Nat.Prime 111111109 := by
  refine prime_of_factorization 111111109 2
    [(2, 2), (3, 1), (53, 1), (174703, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_174703
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_127555871 : Nat.Prime 127555871 := by
  refine prime_of_factorization 127555871 7
    [(2, 1), (5, 1), (13, 1), (981199, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_981199
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_199381121 : Nat.Prime 199381121 := by
  refine prime_of_factorization 199381121 3
    [(2, 7), (5, 1), (311533, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_311533
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_275908007 : Nat.Prime 275908007 := by
  refine prime_of_factorization 275908007 5
    [(2, 1), (11, 1), (19, 1), (660067, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_660067
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_312489043 : Nat.Prime 312489043 := by
  refine prime_of_factorization 312489043 3
    [(2, 1), (3, 1), (52081507, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_52081507
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_317968613 : Nat.Prime 317968613 := by
  refine prime_of_factorization 317968613 2
    [(2, 2), (13, 1), (17, 1), (31, 1), (41, 1), (283, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_370370369 : Nat.Prime 370370369 := by
  refine prime_of_factorization 370370369 3
    [(2, 6), (29, 1), (431, 1), (463, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444103 : Nat.Prime 444444103 := by
  refine prime_of_factorization 444444103 3
    [(2, 1), (3, 2), (24691339, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_24691339
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444197 : Nat.Prime 444444197 := by
  refine prime_of_factorization 444444197 2
    [(2, 2), (7, 1), (15873007, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_15873007
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444199 : Nat.Prime 444444199 := by
  refine prime_of_factorization 444444199 6
    [(2, 1), (3, 1), (11, 1), (29, 1), (232207, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_232207
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444239 : Nat.Prime 444444239 := by
  refine prime_of_factorization 444444239 7
    [(2, 1), (7, 1), (19, 1), (71, 1), (101, 1), (233, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444251 : Nat.Prime 444444251 := by
  refine prime_of_factorization 444444251 2
    [(2, 1), (5, 3), (83, 1), (21419, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_21419
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444313 : Nat.Prime 444444313 := by
  refine prime_of_factorization 444444313 7
    [(2, 3), (3, 1), (13, 3), (8429, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_8429
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444437 : Nat.Prime 444444437 := by
  refine prime_of_factorization 444444437 2
    [(2, 2), (111111109, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_111111109
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_490769207 : Nat.Prime 490769207 := by
  refine prime_of_factorization 490769207 5
    [(2, 1), (47, 1), (83, 1), (62903, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_62903
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_661375661 : Nat.Prime 661375661 := by
  refine prime_of_factorization 661375661 12
    [(2, 2), (5, 1), (11, 1), (751, 1), (4003, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_4003
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1194235901 : Nat.Prime 1194235901 := by
  refine prime_of_factorization 1194235901 3
    [(2, 2), (5, 2), (11, 1), (13, 1), (23, 1), (3631, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_3631
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1364611543 : Nat.Prime 1364611543 := by
  refine prime_of_factorization 1364611543 6
    [(2, 1), (3, 1), (7, 1), (131, 1), (248021, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_248021
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1729662281 : Nat.Prime 1729662281 := by
  refine prime_of_factorization 1729662281 6
    [(2, 3), (5, 1), (17, 1), (2543621, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_2543621
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2176842533 : Nat.Prime 2176842533 := by
  refine prime_of_factorization 2176842533 2
    [(2, 2), (3259, 1), (166987, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · exact cert_3259
    · exact cert_166987
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2448989353 : Nat.Prime 2448989353 := by
  refine prime_of_factorization 2448989353 5
    [(2, 3), (3, 2), (193, 1), (176237, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_176237
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2786096783 : Nat.Prime 2786096783 := by
  refine prime_of_factorization 2786096783 5
    [(2, 1), (7, 2), (17, 1), (467, 1), (3581, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_3581
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_3459324563 : Nat.Prime 3459324563 := by
  refine prime_of_factorization 3459324563 2
    [(2, 1), (1729662281, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_1729662281
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4353685067 : Nat.Prime 4353685067 := by
  refine prime_of_factorization 4353685067 2
    [(2, 1), (2176842533, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_2176842533
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4444444429 : Nat.Prime 4444444429 := by
  refine prime_of_factorization 4444444429 6
    [(2, 2), (3, 1), (370370369, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_370370369
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_8816318281 : Nat.Prime 8816318281 := by
  refine prime_of_factorization 8816318281 38
    [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (47, 1), (67, 1), (101, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_14693936119 : Nat.Prime 14693936119 := by
  refine prime_of_factorization 14693936119 6
    [(2, 1), (3, 1), (2448989353, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_2448989353
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_38857146101 : Nat.Prime 38857146101 := by
  refine prime_of_factorization 38857146101 10
    [(2, 2), (5, 2), (53, 1), (7331537, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_7331537
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444444413 : Nat.Prime 44444444413 := by
  refine prime_of_factorization 44444444413 2
    [(2, 2), (3, 1), (59, 1), (62774639, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_62774639
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_47281323877 : Nat.Prime 47281323877 := by
  refine prime_of_factorization 47281323877 2
    [(2, 2), (3, 1), (31, 1), (6659, 1), (19087, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_6659
    · exact cert_19087
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_60633621343 : Nat.Prime 60633621343 := by
  refine prime_of_factorization 60633621343 3
    [(2, 1), (3, 2), (7, 1), (1193, 1), (403369, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1193
    · exact cert_403369
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_156732662413 : Nat.Prime 156732662413 := by
  refine prime_of_factorization 156732662413 2
    [(2, 2), (3, 2), (4353685067, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_4353685067
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_176995895023 : Nat.Prime 176995895023 := by
  refine prime_of_factorization 176995895023 3
    [(2, 1), (3, 2), (263, 1), (37388233, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_37388233
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_221464703407 : Nat.Prime 221464703407 := by
  refine prime_of_factorization 221464703407 3
    [(2, 1), (3, 1), (89, 1), (163, 1), (2544343, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_2544343
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444193 : Nat.Prime 444444444193 := by
  refine prime_of_factorization 444444444193 5
    [(2, 5), (3, 1), (7, 1), (661375661, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_661375661
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_747214105609 : Nat.Prime 747214105609 := by
  refine prime_of_factorization 747214105609 14
    [(2, 3), (3, 3), (3459324563, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_3459324563
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4444444444277 : Nat.Prime 4444444444277 := by
  refine prime_of_factorization 4444444444277 2
    [(2, 2), (64591, 1), (17202259, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · exact cert_64591
    · exact cert_17202259
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4444444444439 : Nat.Prime 4444444444439 := by
  refine prime_of_factorization 4444444444439 17
    [(2, 1), (47, 1), (47281323877, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_47281323877
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_9561604050301 : Nat.Prime 9561604050301 := by
  refine prime_of_factorization 9561604050301 2
    [(2, 2), (3, 1), (5, 2), (331, 1), (347, 1), (277493, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_277493
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444444444353 : Nat.Prime 44444444444353 := by
  refine prime_of_factorization 44444444444353 5
    [(2, 6), (3, 4), (43, 1), (199381121, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_199381121
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_85663287402503 : Nat.Prime 85663287402503 := by
  refine prime_of_factorization 85663287402503 5
    [(2, 1), (2306587, 1), (18569273, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · exact cert_2306587
    · exact cert_18569273
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444107 : Nat.Prime 444444444444107 := by
  refine prime_of_factorization 444444444444107 2
    [(2, 1), (127, 1), (5503, 1), (317968613, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_5503
    · exact cert_317968613
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444191 : Nat.Prime 444444444444191 := by
  refine prime_of_factorization 444444444444191 7
    [(2, 1), (5, 1), (733, 1), (60633621343, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_60633621343
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444359 : Nat.Prime 444444444444359 := by
  refine prime_of_factorization 444444444444359 7
    [(2, 1), (317, 1), (587, 1), (1194235901, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1194235901
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444379 : Nat.Prime 444444444444379 := by
  refine prime_of_factorization 444444444444379 13
    [(2, 1), (3, 1), (7, 1), (29, 1), (6689, 1), (54551789, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_6689
    · exact cert_54551789
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444521 : Nat.Prime 444444444444521 := by
  refine prime_of_factorization 444444444444521 3
    [(2, 3), (5, 1), (13, 1), (95003, 1), (8996567, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_95003
    · exact cert_8996567
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4357298474945531 : Nat.Prime 4357298474945531 := by
  refine prime_of_factorization 4357298474945531 2
    [(2, 1), (5, 1), (97, 1), (151, 1), (22777, 1), (1306087, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_22777
    · exact cert_1306087
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444444444444411 : Nat.Prime 44444444444444411 := by
  refine prime_of_factorization 44444444444444411 2
    [(2, 1), (5, 1), (6823, 1), (62081, 1), (10492607, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_6823
    · exact cert_62081
    · exact cert_10492607
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_82304526748971193 : Nat.Prime 82304526748971193 := by
  refine prime_of_factorization 82304526748971193 11
    [(2, 3), (3, 1), (379, 1), (70937, 1), (127555871, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_70937
    · exact cert_127555871
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_123251371171504283 : Nat.Prime 123251371171504283 := by
  refine prime_of_factorization 123251371171504283 5
    [(2, 1), (7, 1), (37, 1), (647, 1), (1091, 1), (5279, 1), (63853, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1091
    · exact cert_5279
    · exact cert_63853
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444444163 : Nat.Prime 444444444444444163 := by
  refine prime_of_factorization 444444444444444163 2
    [(2, 1), (3, 1), (17, 1), (4357298474945531, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_4357298474945531
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444444419 : Nat.Prime 444444444444444419 := by
  refine prime_of_factorization 444444444444444419 2
    [(2, 1), (13, 1), (22877, 1), (747214105609, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_22877
    · exact cert_747214105609
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_837879646709836529 : Nat.Prime 837879646709836529 := by
  refine prime_of_factorization 837879646709836529 3
    [(2, 4), (7, 1), (223, 1), (12041, 1), (2786096783, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_12041
    · exact cert_2786096783
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_7407407407407407371 : Nat.Prime 7407407407407407371 := by
  refine prime_of_factorization 7407407407407407371 2
    [(2, 1), (3, 2), (5, 1), (82304526748971193, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_82304526748971193
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_12630191664300899411 : Nat.Prime 12630191664300899411 := by
  refine prime_of_factorization 12630191664300899411 2
    [(2, 1), (5, 1), (53, 1), (134639, 1), (176995895023, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_134639
    · exact cert_176995895023
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444444444444444227 : Nat.Prime 44444444444444444227 := by
  refine prime_of_factorization 44444444444444444227 2
    [(2, 1), (3, 1), (7407407407407407371, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_7407407407407407371
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_74074074074074074061 : Nat.Prime 74074074074074074061 := by
  refine prime_of_factorization 74074074074074074061 6
    [(2, 2), (3, 2), (5, 1), (397, 1), (21783197, 1), (47586263, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_21783197
    · exact cert_47586263
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444444444367 : Nat.Prime 444444444444444444367 := by
  refine prime_of_factorization 444444444444444444367 5
    [(2, 1), (3, 1), (74074074074074074061, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_74074074074074074061
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444444444499 : Nat.Prime 444444444444444444499 := by
  refine prime_of_factorization 444444444444444444499 2
    [(2, 1), (3, 1), (601, 1), (123251371171504283, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_123251371171504283
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_979028123335527668987 : Nat.Prime 979028123335527668987 := by
  refine prime_of_factorization 979028123335527668987 2
    [(2, 1), (11, 1), (10831, 1), (466033, 1), (8816318281, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_10831
    · exact cert_466033
    · exact cert_8816318281
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_2688239016320459193901 : Nat.Prime 2688239016320459193901 := by
  refine prime_of_factorization 2688239016320459193901 14
    [(2, 2), (3, 2), (5, 2), (7, 2), (11, 1), (61, 1), (1601, 1), (58913, 1), (963173, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1601
    · exact cert_58913
    · exact cert_963173
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_55555555555555555555529 : Nat.Prime 55555555555555555555529 := by
  refine prime_of_factorization 55555555555555555555529 3
    [(2, 3), (11, 1), (224449, 1), (9001033, 1), (312489043, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_224449
    · exact cert_9001033
    · exact cert_312489043
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444444444444233 : Nat.Prime 444444444444444444444233 := by
  refine prime_of_factorization 444444444444444444444233 3
    [(2, 3), (55555555555555555555529, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_55555555555555555555529
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1204331079311565718867649 : Nat.Prime 1204331079311565718867649 := by
  refine prime_of_factorization 1204331079311565718867649 3
    [(2, 6), (7, 1), (2688239016320459193901, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_2688239016320459193901
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_1157732320042840206797500656731 : Nat.Prime 1157732320042840206797500656731 := by
  refine prime_of_factorization 1157732320042840206797500656731 2
    [(2, 1), (5, 1), (13, 1), (1489, 1), (259213, 1), (269351, 1), (85663287402503, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1489
    · exact cert_259213
    · exact cert_269351
    · exact cert_85663287402503
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_4059649956478082281296450011533 : Nat.Prime 4059649956478082281296450011533 := by
  refine prime_of_factorization 4059649956478082281296450011533 2
    [(2, 2), (3, 2), (11, 2), (19, 1), (43, 1), (683, 1), (3313, 1), (3889, 1), (469823, 1), (275908007, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_3313
    · exact cert_3889
    · exact cert_469823
    · exact cert_275908007
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_6946393920257041240785003940387 : Nat.Prime 6946393920257041240785003940387 := by
  refine prime_of_factorization 6946393920257041240785003940387 2
    [(2, 1), (3, 1), (1157732320042840206797500656731, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_1157732320042840206797500656731
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_8028302206258124902589770822609 : Nat.Prime 8028302206258124902589770822609 := by
  refine prime_of_factorization 8028302206258124902589770822609 19
    [(2, 4), (3, 3), (13, 1), (1187, 1), (1204331079311565718867649, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1187
    · exact cert_1204331079311565718867649
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444444444444444444444444444509 : Nat.Prime 444444444444444444444444444444444444509 := by
  refine prime_of_factorization 444444444444444444444444444444444444509 2
    [(2, 2), (29, 1), (59, 1), (21727, 1), (490769207, 1), (38857146101, 1), (156732662413, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_21727
    · exact cert_490769207
    · exact cert_38857146101
    · exact cert_156732662413
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444444444444444444444444444444541 : Nat.Prime 444444444444444444444444444444444444444541 := by
  refine prime_of_factorization 444444444444444444444444444444444444444541 13
    [(2, 2), (3, 1), (5, 1), (157, 1), (35315257, 1), (1364611543, 1), (979028123335527668987, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_35315257
    · exact cert_1364611543
    · exact cert_979028123335527668987
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444444444444444444444444444444444223 : Nat.Prime 444444444444444444444444444444444444444444223 := by
  refine prime_of_factorization 444444444444444444444444444444444444444444223 5
    [(2, 1), (3, 1), (37, 1), (139, 1), (1361, 1), (837879646709836529, 1), (12630191664300899411, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1361
    · exact cert_837879646709836529
    · exact cert_12630191664300899411
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444444444444444444444444444444444444137 : Nat.Prime 444444444444444444444444444444444444444444444137 := by
  refine prime_of_factorization 444444444444444444444444444444444444444444444137 5
    [(2, 3), (7, 2), (11, 1), (67, 1), (221464703407, 1), (6946393920257041240785003940387, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_221464703407
    · exact cert_6946393920257041240785003940387
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_9259259259259259259259259259259259259259259259259 : Nat.Prime 9259259259259259259259259259259259259259259259259 := by
  refine prime_of_factorization 9259259259259259259259259259259259259259259259259 2
    [(2, 1), (3, 1), (25870109, 1), (14693936119, 1), (4059649956478082281296450011533, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_25870109
    · exact cert_14693936119
    · exact cert_4059649956478082281296450011533
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_444444444444444444444444444444444444444444444444433 : Nat.Prime 444444444444444444444444444444444444444444444444433 := by
  refine prime_of_factorization 444444444444444444444444444444444444444444444444433 5
    [(2, 4), (3, 1), (9259259259259259259259259259259259259259259259259, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_9259259259259259259259259259259259259259259259259
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_44444444444444444444444444444444444444444444444444431 : Nat.Prime 44444444444444444444444444444444444444444444444444431 := by
  refine prime_of_factorization 44444444444444444444444444444444444444444444444444431 6
    [(2, 1), (3, 2), (5, 1), (6433103, 1), (9561604050301, 1), (8028302206258124902589770822609, 1)] ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_6433103
    · exact cert_9561604050301
    · exact cert_8028302206258124902589770822609
  · decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide +kernel

private theorem prime_eq (n p : ℕ) (hp : Nat.Prime p)
    (hc : Nat.count Nat.Prime p = n - 1) : prime n = p := by
  unfold prime
  rw [← hc]
  exact Nat.nth_count hp

private theorem row (n p k v : ℕ) (hp : Nat.Prime p)
    (hc : Nat.count Nat.Prime p = n - 1) (hk : 1 ≤ k)
    (hv : prefixed k p = v) (hvprime : Nat.Prime v) : HasPrime n := by
  refine ⟨k, hk, ?_⟩
  rw [prime_eq n p hp hc, hv]
  exact hvprime

end A114786Finite

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a114786_R1.H1 := by
  intro n hn hN
  interval_cases n
  · exact A114786Finite.row 4 7 1 47
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) (by norm_num)
  · exact A114786Finite.row 5 11 15 44444444444444411
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444444444444411
  · exact A114786Finite.row 6 13 9 44444444413
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444444413
  · exact A114786Finite.row 7 17 3 44417
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44417
  · exact A114786Finite.row 8 19 1 419
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) (by norm_num)
  · exact A114786Finite.row 9 23 2 4423
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4423
  · exact A114786Finite.row 10 29 8 4444444429
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4444444429
  · exact A114786Finite.row 11 31 1 431
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) (by norm_num)
  · exact A114786Finite.row 12 37 7 444444437
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444437
  · exact A114786Finite.row 13 41 2 4441
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4441
  · exact A114786Finite.row 14 43 1 443
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) (by norm_num)
  · exact A114786Finite.row 15 47 2 4447
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4447
  · exact A114786Finite.row 16 53 3 44453
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44453
  · exact A114786Finite.row 17 59 6 44444459
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444459
  · exact A114786Finite.row 18 61 1 461
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) (by norm_num)
  · exact A114786Finite.row 19 67 1 467
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) (by norm_num)
  · exact A114786Finite.row 20 71 5 4444471
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4444471
  · exact A114786Finite.row 21 73 4 444473
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444473
  · exact A114786Finite.row 22 79 1 479
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) (by norm_num)
  · exact A114786Finite.row 23 83 2 4483
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4483
  · exact A114786Finite.row 24 89 6 44444489
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444489
  · exact A114786Finite.row 25 97 3 44497
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44497
  · exact A114786Finite.row 26 101 2 44101
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44101
  · exact A114786Finite.row 27 103 6 444444103
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444103
  · exact A114786Finite.row 28 107 12 444444444444107
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444107
  · exact A114786Finite.row 29 109 3 444109
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444109
  · exact A114786Finite.row 30 113 3 444113
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444113
  · exact A114786Finite.row 31 127 1 4127
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4127
  · exact A114786Finite.row 32 131 2 44131
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44131
  · exact A114786Finite.row 33 137 45 444444444444444444444444444444444444444444444137
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444444444444444444444444444444444444137
  · exact A114786Finite.row 34 139 1 4139
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4139
  · exact A114786Finite.row 35 149 5 44444149
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444149
  · exact A114786Finite.row 36 151 3 444151
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444151
  · exact A114786Finite.row 37 157 1 4157
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4157
  · exact A114786Finite.row 38 163 15 444444444444444163
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444444163
  · exact A114786Finite.row 39 167 3 444167
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444167
  · exact A114786Finite.row 40 173 3 444173
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444173
  · exact A114786Finite.row 41 179 2 44179
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44179
  · exact A114786Finite.row 42 181 3 444181
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444181
  · exact A114786Finite.row 43 191 12 444444444444191
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444191
  · exact A114786Finite.row 44 193 9 444444444193
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444193
  · exact A114786Finite.row 45 197 6 444444197
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444197
  · exact A114786Finite.row 46 199 6 444444199
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444199
  · exact A114786Finite.row 47 211 1 4211
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4211
  · exact A114786Finite.row 48 223 42 444444444444444444444444444444444444444444223
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444444444444444444444444444444444223
  · exact A114786Finite.row 49 227 17 44444444444444444227
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444444444444444227
  · exact A114786Finite.row 50 229 1 4229
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4229
  · exact A114786Finite.row 51 233 21 444444444444444444444233
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444444444444233
  · exact A114786Finite.row 52 239 6 444444239
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444239
  · exact A114786Finite.row 53 241 1 4241
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4241
  · exact A114786Finite.row 54 251 6 444444251
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444251
  · exact A114786Finite.row 55 257 2 44257
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44257
  · exact A114786Finite.row 56 263 2 44263
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44263
  · exact A114786Finite.row 57 269 2 44269
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44269
  · exact A114786Finite.row 58 271 1 4271
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4271
  · exact A114786Finite.row 59 277 10 4444444444277
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4444444444277
  · exact A114786Finite.row 60 281 2 44281
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44281
  · exact A114786Finite.row 61 283 1 4283
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4283
  · exact A114786Finite.row 62 293 2 44293
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44293
  · exact A114786Finite.row 63 307 3 444307
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444307
  · exact A114786Finite.row 64 311 5 44444311
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444311
  · exact A114786Finite.row 65 313 6 444444313
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444313
  · exact A114786Finite.row 66 317 5 44444317
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444317
  · exact A114786Finite.row 67 331 4 4444331
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4444331
  · exact A114786Finite.row 68 337 1 4337
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4337
  · exact A114786Finite.row 69 347 3 444347
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444347
  · exact A114786Finite.row 70 349 1 4349
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4349
  · exact A114786Finite.row 71 353 11 44444444444353
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444444444353
  · exact A114786Finite.row 72 359 12 444444444444359
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444359
  · exact A114786Finite.row 73 367 18 444444444444444444367
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444444444367
  · exact A114786Finite.row 74 373 1 4373
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4373
  · exact A114786Finite.row 75 379 12 444444444444379
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444379
  · exact A114786Finite.row 76 383 2 44383
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44383
  · exact A114786Finite.row 77 389 2 44389
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44389
  · exact A114786Finite.row 78 397 1 4397
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4397
  · exact A114786Finite.row 79 401 3 444401
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444401
  · exact A114786Finite.row 80 409 1 4409
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4409
  · exact A114786Finite.row 81 419 15 444444444444444419
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444444419
  · exact A114786Finite.row 82 421 1 4421
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4421
  · exact A114786Finite.row 83 431 50 44444444444444444444444444444444444444444444444444431
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444444444444444444444444444444444444444444444444431
  · exact A114786Finite.row 84 433 48 444444444444444444444444444444444444444444444444433
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444444444444444444444444444444444444444433
  · exact A114786Finite.row 85 439 10 4444444444439
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4444444444439
  · exact A114786Finite.row 86 443 3 444443
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444443
  · exact A114786Finite.row 87 449 2 44449
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44449
  · exact A114786Finite.row 88 457 1 4457
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4457
  · exact A114786Finite.row 89 461 3 444461
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444461
  · exact A114786Finite.row 90 463 1 4463
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4463
  · exact A114786Finite.row 91 467 5 44444467
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444467
  · exact A114786Finite.row 92 479 5 44444479
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444479
  · exact A114786Finite.row 93 487 3 444487
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444487
  · exact A114786Finite.row 94 491 2 44491
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44491
  · exact A114786Finite.row 95 499 18 444444444444444444499
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444444444499
  · exact A114786Finite.row 96 503 5 44444503
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_44444503
  · exact A114786Finite.row 97 509 36 444444444444444444444444444444444444509
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444444444444444444444444444509
  · exact A114786Finite.row 98 521 12 444444444444521
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444521
  · exact A114786Finite.row 99 523 1 4523
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_4523
  · exact A114786Finite.row 100 541 39 444444444444444444444444444444444444444541
      (by norm_num) (by decide +kernel) (by omega) (by decide +kernel) A114786Finite.cert_444444444444444444444444444444444444444541
