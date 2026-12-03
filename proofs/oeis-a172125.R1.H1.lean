import OMAReductions.R_oeis_a172125_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Data.List.Prime
import Mathlib.Tactic.NormNum.Prime

-- Kernel certificates for the finite range 1 <= n <= 100.
-- The tail n > 100 remains the separate open hypothesis H2.

private theorem a172125_lucas (p : ℕ) (a : ZMod p) (fs : List ℕ)
    (hprod : fs.prod = p - 1) (hp : a ^ (p - 1) = 1)
    (hf : ∀ q ∈ fs, q.Prime ∧ a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p a hp
  intro q hq hd
  rw [← hprod] at hd
  exact (hf q (mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hf r hr).1.prime) hd)).2

private theorem a172125_prime_2 : Nat.Prime 2 := by norm_num

private theorem a172125_prime_3 : Nat.Prime 3 := by norm_num

private theorem a172125_prime_5 : Nat.Prime 5 := by norm_num

private theorem a172125_prime_7 : Nat.Prime 7 := by norm_num

private theorem a172125_prime_11 : Nat.Prime 11 := by norm_num

private theorem a172125_prime_13 : Nat.Prime 13 := by norm_num

private theorem a172125_prime_17 : Nat.Prime 17 := by norm_num

private theorem a172125_prime_19 : Nat.Prime 19 := by norm_num

private theorem a172125_prime_23 : Nat.Prime 23 := by norm_num

private theorem a172125_prime_29 : Nat.Prime 29 := by norm_num

private theorem a172125_prime_31 : Nat.Prime 31 := by norm_num

private theorem a172125_prime_37 : Nat.Prime 37 := by norm_num

private theorem a172125_prime_41 : Nat.Prime 41 := by norm_num

private theorem a172125_prime_43 : Nat.Prime 43 := by norm_num

private theorem a172125_prime_47 : Nat.Prime 47 := by norm_num

private theorem a172125_prime_53 : Nat.Prime 53 := by norm_num

private theorem a172125_prime_59 : Nat.Prime 59 := by norm_num

private theorem a172125_prime_61 : Nat.Prime 61 := by norm_num

private theorem a172125_prime_67 : Nat.Prime 67 := by norm_num

private theorem a172125_prime_71 : Nat.Prime 71 := by norm_num

private theorem a172125_prime_73 : Nat.Prime 73 := by norm_num

private theorem a172125_prime_79 : Nat.Prime 79 := by norm_num

private theorem a172125_prime_83 : Nat.Prime 83 := by norm_num

private theorem a172125_prime_89 : Nat.Prime 89 := by norm_num

private theorem a172125_prime_97 : Nat.Prime 97 := by norm_num

private theorem a172125_prime_109 : Nat.Prime 109 := by norm_num

private theorem a172125_prime_131 : Nat.Prime 131 := by norm_num

private theorem a172125_prime_181 : Nat.Prime 181 := by norm_num

private theorem a172125_prime_239 : Nat.Prime 239 := by norm_num

private theorem a172125_prime_271 : Nat.Prime 271 := by norm_num

private theorem a172125_prime_379 : Nat.Prime 379 := by norm_num

private theorem a172125_prime_461 : Nat.Prime 461 := by norm_num

private theorem a172125_prime_503 : Nat.Prime 503 := by norm_num

private theorem a172125_prime_701 : Nat.Prime 701 := by norm_num

private theorem a172125_prime_811 : Nat.Prime 811 := by norm_num

private theorem a172125_prime_991 : Nat.Prime 991 := by norm_num

private theorem a172125_prime_1259 : Nat.Prime 1259 := by norm_num

private theorem a172125_prime_1559 : Nat.Prime 1559 := by norm_num

private theorem a172125_prime_1721 : Nat.Prime 1721 := by norm_num

private theorem a172125_prime_2069 : Nat.Prime 2069 := by norm_num

private theorem a172125_prime_2161 : Nat.Prime 2161 := by norm_num

private theorem a172125_prime_2549 : Nat.Prime 2549 := by norm_num

private theorem a172125_prime_2861 : Nat.Prime 2861 := by norm_num

private theorem a172125_prime_3079 : Nat.Prime 3079 := by norm_num

private theorem a172125_prime_3191 : Nat.Prime 3191 := by norm_num

private theorem a172125_prime_3539 : Nat.Prime 3539 := by norm_num

private theorem a172125_prime_4159 : Nat.Prime 4159 := by norm_num

private theorem a172125_prime_4289 : Nat.Prime 4289 := by norm_num

private theorem a172125_prime_4421 : Nat.Prime 4421 := by norm_num

private theorem a172125_prime_4969 : Nat.Prime 4969 := by norm_num

private theorem a172125_prime_5813 : Nat.Prime 5813 := by norm_num

private theorem a172125_prime_5851 : Nat.Prime 5851 := by norm_num

private theorem a172125_prime_6971 : Nat.Prime 6971 := by norm_num

private theorem a172125_prime_7309 : Nat.Prime 7309 := by norm_num

private theorem a172125_prime_7481 : Nat.Prime 7481 := by norm_num

private theorem a172125_prime_8009 : Nat.Prime 8009 := by norm_num

private theorem a172125_prime_8741 : Nat.Prime 8741 := by norm_num

private theorem a172125_prime_8929 : Nat.Prime 8929 := by norm_num

private theorem a172125_prime_9311 : Nat.Prime 9311 := by norm_num

private theorem a172125_prime_10099 : Nat.Prime 10099 := by
  apply a172125_lucas 10099 2 [2, 3, 3, 3, 11, 17]
  · decide
  · change (2 : ZMod 10099) ^ 10098 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 10099) ^ 5049 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 10099) ^ 3366 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 10099) ^ 3366 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 10099) ^ 3366 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (2 : ZMod 10099) ^ 918 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_17, ?_⟩
      change (2 : ZMod 10099) ^ 594 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_467 : Nat.Prime 467 := by norm_num

private theorem a172125_prime_12143 : Nat.Prime 12143 := by
  apply a172125_lucas 12143 10 [2, 13, 467]
  · decide
  · change (10 : ZMod 12143) ^ 12142 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (10 : ZMod 12143) ^ 6071 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13, ?_⟩
      change (10 : ZMod 12143) ^ 934 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_467, ?_⟩
      change (10 : ZMod 12143) ^ 26 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_6899 : Nat.Prime 6899 := by norm_num

private theorem a172125_prime_13799 : Nat.Prime 13799 := by
  apply a172125_lucas 13799 7 [2, 6899]
  · decide
  · change (7 : ZMod 13799) ^ 13798 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 13799) ^ 6899 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_6899, ?_⟩
      change (7 : ZMod 13799) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_2677 : Nat.Prime 2677 := by norm_num

private theorem a172125_prime_10709 : Nat.Prime 10709 := by
  apply a172125_lucas 10709 2 [2, 2, 2677]
  · decide
  · change (2 : ZMod 10709) ^ 10708 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 10709) ^ 5354 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 10709) ^ 5354 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2677, ?_⟩
      change (2 : ZMod 10709) ^ 4 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_21419 : Nat.Prime 21419 := by
  apply a172125_lucas 21419 2 [2, 10709]
  · decide
  · change (2 : ZMod 21419) ^ 21418 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 21419) ^ 10709 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_10709, ?_⟩
      change (2 : ZMod 21419) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_42839 : Nat.Prime 42839 := by
  apply a172125_lucas 42839 11 [2, 21419]
  · decide
  · change (11 : ZMod 42839) ^ 42838 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 42839) ^ 21419 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_21419, ?_⟩
      change (11 : ZMod 42839) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_149 : Nat.Prime 149 := by norm_num

private theorem a172125_prime_54833 : Nat.Prime 54833 := by
  apply a172125_lucas 54833 3 [2, 2, 2, 2, 23, 149]
  · decide
  · change (3 : ZMod 54833) ^ 54832 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 54833) ^ 27416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 54833) ^ 27416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 54833) ^ 27416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 54833) ^ 27416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23, ?_⟩
      change (3 : ZMod 54833) ^ 2384 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_149, ?_⟩
      change (3 : ZMod 54833) ^ 368 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_257 : Nat.Prime 257 := by norm_num

private theorem a172125_prime_34439 : Nat.Prime 34439 := by
  apply a172125_lucas 34439 11 [2, 67, 257]
  · decide
  · change (11 : ZMod 34439) ^ 34438 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 34439) ^ 17219 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_67, ?_⟩
      change (11 : ZMod 34439) ^ 514 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_257, ?_⟩
      change (11 : ZMod 34439) ^ 134 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_68879 : Nat.Prime 68879 := by
  apply a172125_lucas 68879 13 [2, 34439]
  · decide
  · change (13 : ZMod 68879) ^ 68878 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (13 : ZMod 68879) ^ 34439 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_34439, ?_⟩
      change (13 : ZMod 68879) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_2909 : Nat.Prime 2909 := by norm_num

private theorem a172125_prime_110543 : Nat.Prime 110543 := by
  apply a172125_lucas 110543 5 [2, 19, 2909]
  · decide
  · change (5 : ZMod 110543) ^ 110542 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 110543) ^ 55271 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_19, ?_⟩
      change (5 : ZMod 110543) ^ 5818 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2909, ?_⟩
      change (5 : ZMod 110543) ^ 38 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_195053 : Nat.Prime 195053 := by
  apply a172125_lucas 195053 2 [2, 2, 11, 11, 13, 31]
  · decide
  · change (2 : ZMod 195053) ^ 195052 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 195053) ^ 97526 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 195053) ^ 97526 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (2 : ZMod 195053) ^ 17732 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (2 : ZMod 195053) ^ 17732 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13, ?_⟩
      change (2 : ZMod 195053) ^ 15004 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_31, ?_⟩
      change (2 : ZMod 195053) ^ 6292 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_251 : Nat.Prime 251 := by norm_num

private theorem a172125_prime_409 : Nat.Prime 409 := by norm_num

private theorem a172125_prime_205319 : Nat.Prime 205319 := by
  apply a172125_lucas 205319 7 [2, 251, 409]
  · decide
  · change (7 : ZMod 205319) ^ 205318 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 205319) ^ 102659 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_251, ?_⟩
      change (7 : ZMod 205319) ^ 818 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_409, ?_⟩
      change (7 : ZMod 205319) ^ 502 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_2221 : Nat.Prime 2221 := by norm_num

private theorem a172125_prime_262079 : Nat.Prime 262079 := by
  apply a172125_lucas 262079 11 [2, 59, 2221]
  · decide
  · change (11 : ZMod 262079) ^ 262078 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 262079) ^ 131039 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_59, ?_⟩
      change (11 : ZMod 262079) ^ 4442 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2221, ?_⟩
      change (11 : ZMod 262079) ^ 118 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_21433 : Nat.Prime 21433 := by
  apply a172125_lucas 21433 5 [2, 2, 2, 3, 19, 47]
  · decide
  · change (5 : ZMod 21433) ^ 21432 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 21433) ^ 10716 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 21433) ^ 10716 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 21433) ^ 10716 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (5 : ZMod 21433) ^ 7144 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_19, ?_⟩
      change (5 : ZMod 21433) ^ 1128 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_47, ?_⟩
      change (5 : ZMod 21433) ^ 456 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_342929 : Nat.Prime 342929 := by
  apply a172125_lucas 342929 3 [2, 2, 2, 2, 21433]
  · decide
  · change (3 : ZMod 342929) ^ 342928 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 342929) ^ 171464 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 342929) ^ 171464 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 342929) ^ 171464 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 342929) ^ 171464 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_21433, ?_⟩
      change (3 : ZMod 342929) ^ 16 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_7079 : Nat.Prime 7079 := by norm_num

private theorem a172125_prime_438899 : Nat.Prime 438899 := by
  apply a172125_lucas 438899 2 [2, 31, 7079]
  · decide
  · change (2 : ZMod 438899) ^ 438898 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 438899) ^ 219449 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_31, ?_⟩
      change (2 : ZMod 438899) ^ 14158 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7079, ?_⟩
      change (2 : ZMod 438899) ^ 62 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_6997 : Nat.Prime 6997 := by norm_num

private theorem a172125_prime_657719 : Nat.Prime 657719 := by
  apply a172125_lucas 657719 17 [2, 47, 6997]
  · decide
  · change (17 : ZMod 657719) ^ 657718 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (17 : ZMod 657719) ^ 328859 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_47, ?_⟩
      change (17 : ZMod 657719) ^ 13994 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_6997, ?_⟩
      change (17 : ZMod 657719) ^ 94 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_9803 : Nat.Prime 9803 := by norm_num

private theorem a172125_prime_235273 : Nat.Prime 235273 := by
  apply a172125_lucas 235273 5 [2, 2, 2, 3, 9803]
  · decide
  · change (5 : ZMod 235273) ^ 235272 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 235273) ^ 117636 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 235273) ^ 117636 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 235273) ^ 117636 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (5 : ZMod 235273) ^ 78424 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_9803, ?_⟩
      change (5 : ZMod 235273) ^ 24 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_941093 : Nat.Prime 941093 := by
  apply a172125_lucas 941093 2 [2, 2, 235273]
  · decide
  · change (2 : ZMod 941093) ^ 941092 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 941093) ^ 470546 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 941093) ^ 470546 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_235273, ?_⟩
      change (2 : ZMod 941093) ^ 4 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_983 : Nat.Prime 983 := by norm_num

private theorem a172125_prime_23593 : Nat.Prime 23593 := by
  apply a172125_lucas 23593 5 [2, 2, 2, 3, 983]
  · decide
  · change (5 : ZMod 23593) ^ 23592 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 23593) ^ 11796 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 23593) ^ 11796 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 23593) ^ 11796 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (5 : ZMod 23593) ^ 7864 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_983, ?_⟩
      change (5 : ZMod 23593) ^ 24 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_3916439 : Nat.Prime 3916439 := by
  apply a172125_lucas 3916439 7 [2, 83, 23593]
  · decide
  · change (7 : ZMod 3916439) ^ 3916438 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 3916439) ^ 1958219 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_83, ?_⟩
      change (7 : ZMod 3916439) ^ 47186 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23593, ?_⟩
      change (7 : ZMod 3916439) ^ 166 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1624349 : Nat.Prime 1624349 := by
  apply a172125_lucas 1624349 2 [2, 2, 11, 19, 29, 67]
  · decide
  · change (2 : ZMod 1624349) ^ 1624348 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 1624349) ^ 812174 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 1624349) ^ 812174 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (2 : ZMod 1624349) ^ 147668 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_19, ?_⟩
      change (2 : ZMod 1624349) ^ 85492 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_29, ?_⟩
      change (2 : ZMod 1624349) ^ 56012 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_67, ?_⟩
      change (2 : ZMod 1624349) ^ 24244 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_3248699 : Nat.Prime 3248699 := by
  apply a172125_lucas 3248699 2 [2, 1624349]
  · decide
  · change (2 : ZMod 3248699) ^ 3248698 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 3248699) ^ 1624349 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1624349, ?_⟩
      change (2 : ZMod 3248699) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_6497399 : Nat.Prime 6497399 := by
  apply a172125_lucas 6497399 19 [2, 3248699]
  · decide
  · change (19 : ZMod 6497399) ^ 6497398 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (19 : ZMod 6497399) ^ 3248699 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3248699, ?_⟩
      change (19 : ZMod 6497399) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_2777 : Nat.Prime 2777 := by norm_num

private theorem a172125_prime_1399609 : Nat.Prime 1399609 := by
  apply a172125_lucas 1399609 11 [2, 2, 2, 3, 3, 7, 2777]
  · decide
  · change (11 : ZMod 1399609) ^ 1399608 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 1399609) ^ 699804 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 1399609) ^ 699804 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 1399609) ^ 699804 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (11 : ZMod 1399609) ^ 466536 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (11 : ZMod 1399609) ^ 466536 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7, ?_⟩
      change (11 : ZMod 1399609) ^ 199944 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2777, ?_⟩
      change (11 : ZMod 1399609) ^ 504 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_30791399 : Nat.Prime 30791399 := by
  apply a172125_lucas 30791399 7 [2, 11, 1399609]
  · decide
  · change (7 : ZMod 30791399) ^ 30791398 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 30791399) ^ 15395699 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (7 : ZMod 30791399) ^ 2799218 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1399609, ?_⟩
      change (7 : ZMod 30791399) ^ 22 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_210491 : Nat.Prime 210491 := by
  apply a172125_lucas 210491 6 [2, 5, 7, 31, 97]
  · decide
  · change (6 : ZMod 210491) ^ 210490 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (6 : ZMod 210491) ^ 105245 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (6 : ZMod 210491) ^ 42098 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7, ?_⟩
      change (6 : ZMod 210491) ^ 30070 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_31, ?_⟩
      change (6 : ZMod 210491) ^ 6790 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_97, ?_⟩
      change (6 : ZMod 210491) ^ 2170 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_23154011 : Nat.Prime 23154011 := by
  apply a172125_lucas 23154011 2 [2, 5, 11, 210491]
  · decide
  · change (2 : ZMod 23154011) ^ 23154010 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 23154011) ^ 11577005 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (2 : ZMod 23154011) ^ 4630802 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (2 : ZMod 23154011) ^ 2104910 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_210491, ?_⟩
      change (2 : ZMod 23154011) ^ 110 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_46308023 : Nat.Prime 46308023 := by
  apply a172125_lucas 46308023 5 [2, 23154011]
  · decide
  · change (5 : ZMod 46308023) ^ 46308022 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 46308023) ^ 23154011 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23154011, ?_⟩
      change (5 : ZMod 46308023) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_107 : Nat.Prime 107 := by norm_num

private theorem a172125_prime_3659401 : Nat.Prime 3659401 := by
  apply a172125_lucas 3659401 71 [2, 2, 2, 3, 3, 5, 5, 19, 107]
  · decide
  · change (71 : ZMod 3659401) ^ 3659400 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (71 : ZMod 3659401) ^ 1829700 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (71 : ZMod 3659401) ^ 1829700 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (71 : ZMod 3659401) ^ 1829700 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (71 : ZMod 3659401) ^ 1219800 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (71 : ZMod 3659401) ^ 1219800 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (71 : ZMod 3659401) ^ 731880 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (71 : ZMod 3659401) ^ 731880 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_19, ?_⟩
      change (71 : ZMod 3659401) ^ 192600 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_107, ?_⟩
      change (71 : ZMod 3659401) ^ 34200 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_36594011 : Nat.Prime 36594011 := by
  apply a172125_lucas 36594011 2 [2, 5, 3659401]
  · decide
  · change (2 : ZMod 36594011) ^ 36594010 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 36594011) ^ 18297005 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (2 : ZMod 36594011) ^ 7318802 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3659401, ?_⟩
      change (2 : ZMod 36594011) ^ 10 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_73188023 : Nat.Prime 73188023 := by
  apply a172125_lucas 73188023 5 [2, 36594011]
  · decide
  · change (5 : ZMod 73188023) ^ 73188022 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 73188023) ^ 36594011 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_36594011, ?_⟩
      change (5 : ZMod 73188023) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1583 : Nat.Prime 1583 := by norm_num

private theorem a172125_prime_2011 : Nat.Prime 2011 := by norm_num

private theorem a172125_prime_24133 : Nat.Prime 24133 := by
  apply a172125_lucas 24133 6 [2, 2, 3, 2011]
  · decide
  · change (6 : ZMod 24133) ^ 24132 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (6 : ZMod 24133) ^ 12066 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (6 : ZMod 24133) ^ 12066 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (6 : ZMod 24133) ^ 8044 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2011, ?_⟩
      change (6 : ZMod 24133) ^ 12 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_76405079 : Nat.Prime 76405079 := by
  apply a172125_lucas 76405079 7 [2, 1583, 24133]
  · decide
  · change (7 : ZMod 76405079) ^ 76405078 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 76405079) ^ 38202539 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1583, ?_⟩
      change (7 : ZMod 76405079) ^ 48266 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_24133, ?_⟩
      change (7 : ZMod 76405079) ^ 3166 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_6679 : Nat.Prime 6679 := by norm_num

private theorem a172125_prime_66791 : Nat.Prime 66791 := by
  apply a172125_lucas 66791 7 [2, 5, 6679]
  · decide
  · change (7 : ZMod 66791) ^ 66790 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 66791) ^ 33395 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (7 : ZMod 66791) ^ 13358 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_6679, ?_⟩
      change (7 : ZMod 66791) ^ 10 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_86694719 : Nat.Prime 86694719 := by
  apply a172125_lucas 86694719 11 [2, 11, 59, 66791]
  · decide
  · change (11 : ZMod 86694719) ^ 86694718 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 86694719) ^ 43347359 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (11 : ZMod 86694719) ^ 7881338 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_59, ?_⟩
      change (11 : ZMod 86694719) ^ 1469402 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_66791, ?_⟩
      change (11 : ZMod 86694719) ^ 1298 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_863 : Nat.Prime 863 := by norm_num

private theorem a172125_prime_487 : Nat.Prime 487 := by norm_num

private theorem a172125_prime_280513 : Nat.Prime 280513 := by
  apply a172125_lucas 280513 5 [2, 2, 2, 2, 2, 2, 3, 3, 487]
  · decide
  · change (5 : ZMod 280513) ^ 280512 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 280513) ^ 140256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 280513) ^ 140256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 280513) ^ 140256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 280513) ^ 140256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 280513) ^ 140256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 280513) ^ 140256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (5 : ZMod 280513) ^ 93504 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (5 : ZMod 280513) ^ 93504 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_487, ?_⟩
      change (5 : ZMod 280513) ^ 576 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_484165439 : Nat.Prime 484165439 := by
  apply a172125_lucas 484165439 7 [2, 863, 280513]
  · decide
  · change (7 : ZMod 484165439) ^ 484165438 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 484165439) ^ 242082719 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_863, ?_⟩
      change (7 : ZMod 484165439) ^ 561026 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_280513, ?_⟩
      change (7 : ZMod 484165439) ^ 1726 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_968330879 : Nat.Prime 968330879 := by
  apply a172125_lucas 968330879 23 [2, 484165439]
  · decide
  · change (23 : ZMod 968330879) ^ 968330878 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (23 : ZMod 968330879) ^ 484165439 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_484165439, ?_⟩
      change (23 : ZMod 968330879) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_103 : Nat.Prime 103 := by norm_num

private theorem a172125_prime_43093 : Nat.Prime 43093 := by
  apply a172125_lucas 43093 5 [2, 2, 3, 3, 3, 3, 7, 19]
  · decide
  · change (5 : ZMod 43093) ^ 43092 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 43093) ^ 21546 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 43093) ^ 21546 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (5 : ZMod 43093) ^ 14364 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (5 : ZMod 43093) ^ 14364 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (5 : ZMod 43093) ^ 14364 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (5 : ZMod 43093) ^ 14364 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7, ?_⟩
      change (5 : ZMod 43093) ^ 6156 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_19, ?_⟩
      change (5 : ZMod 43093) ^ 2268 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_172373 : Nat.Prime 172373 := by
  apply a172125_lucas 172373 2 [2, 2, 43093]
  · decide
  · change (2 : ZMod 172373) ^ 172372 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 172373) ^ 86186 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 172373) ^ 86186 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_43093, ?_⟩
      change (2 : ZMod 172373) ^ 4 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_7584413 : Nat.Prime 7584413 := by
  apply a172125_lucas 7584413 2 [2, 2, 11, 172373]
  · decide
  · change (2 : ZMod 7584413) ^ 7584412 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 7584413) ^ 3792206 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 7584413) ^ 3792206 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (2 : ZMod 7584413) ^ 689492 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_172373, ?_⟩
      change (2 : ZMod 7584413) ^ 44 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1562389079 : Nat.Prime 1562389079 := by
  apply a172125_lucas 1562389079 11 [2, 103, 7584413]
  · decide
  · change (11 : ZMod 1562389079) ^ 1562389078 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 1562389079) ^ 781194539 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_103, ?_⟩
      change (11 : ZMod 1562389079) ^ 15168826 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7584413, ?_⟩
      change (11 : ZMod 1562389079) ^ 206 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_2539 : Nat.Prime 2539 := by norm_num

private theorem a172125_prime_1009 : Nat.Prime 1009 := by norm_num

private theorem a172125_prime_343061 : Nat.Prime 343061 := by
  apply a172125_lucas 343061 3 [2, 2, 5, 17, 1009]
  · decide
  · change (3 : ZMod 343061) ^ 343060 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 343061) ^ 171530 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 343061) ^ 171530 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (3 : ZMod 343061) ^ 68612 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_17, ?_⟩
      change (3 : ZMod 343061) ^ 20180 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1009, ?_⟩
      change (3 : ZMod 343061) ^ 340 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1742063759 : Nat.Prime 1742063759 := by
  apply a172125_lucas 1742063759 7 [2, 2539, 343061]
  · decide
  · change (7 : ZMod 1742063759) ^ 1742063758 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 1742063759) ^ 871031879 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2539, ?_⟩
      change (7 : ZMod 1742063759) ^ 686122 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_343061, ?_⟩
      change (7 : ZMod 1742063759) ^ 5078 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_3484127519 : Nat.Prime 3484127519 := by
  apply a172125_lucas 3484127519 11 [2, 1742063759]
  · decide
  · change (11 : ZMod 3484127519) ^ 3484127518 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 3484127519) ^ 1742063759 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1742063759, ?_⟩
      change (11 : ZMod 3484127519) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_163 : Nat.Prime 163 := by norm_num

private theorem a172125_prime_151 : Nat.Prime 151 := by norm_num

private theorem a172125_prime_7696123 : Nat.Prime 7696123 := by
  apply a172125_lucas 7696123 2 [2, 3, 7, 23, 31, 257]
  · decide
  · change (2 : ZMod 7696123) ^ 7696122 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 7696123) ^ 3848061 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 7696123) ^ 2565374 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7, ?_⟩
      change (2 : ZMod 7696123) ^ 1099446 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23, ?_⟩
      change (2 : ZMod 7696123) ^ 334614 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_31, ?_⟩
      change (2 : ZMod 7696123) ^ 248262 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_257, ?_⟩
      change (2 : ZMod 7696123) ^ 29946 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_4648458293 : Nat.Prime 4648458293 := by
  apply a172125_lucas 4648458293 2 [2, 2, 151, 7696123]
  · decide
  · change (2 : ZMod 4648458293) ^ 4648458292 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 4648458293) ^ 2324229146 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 4648458293) ^ 2324229146 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_151, ?_⟩
      change (2 : ZMod 4648458293) ^ 30784492 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7696123, ?_⟩
      change (2 : ZMod 4648458293) ^ 604 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1515397403519 : Nat.Prime 1515397403519 := by
  apply a172125_lucas 1515397403519 17 [2, 163, 4648458293]
  · decide
  · change (17 : ZMod 1515397403519) ^ 1515397403518 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (17 : ZMod 1515397403519) ^ 757698701759 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_163, ?_⟩
      change (17 : ZMod 1515397403519) ^ 9296916586 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_4648458293, ?_⟩
      change (17 : ZMod 1515397403519) ^ 326 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_2711 : Nat.Prime 2711 := by norm_num

private theorem a172125_prime_2113 : Nat.Prime 2113 := by norm_num

private theorem a172125_prime_266239 : Nat.Prime 266239 := by
  apply a172125_lucas 266239 6 [2, 3, 3, 7, 2113]
  · decide
  · change (6 : ZMod 266239) ^ 266238 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (6 : ZMod 266239) ^ 133119 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (6 : ZMod 266239) ^ 88746 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (6 : ZMod 266239) ^ 88746 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7, ?_⟩
      change (6 : ZMod 266239) ^ 38034 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2113, ?_⟩
      change (6 : ZMod 266239) ^ 126 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_160808357 : Nat.Prime 160808357 := by
  apply a172125_lucas 160808357 2 [2, 2, 151, 266239]
  · decide
  · change (2 : ZMod 160808357) ^ 160808356 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 160808357) ^ 80404178 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 160808357) ^ 80404178 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_151, ?_⟩
      change (2 : ZMod 160808357) ^ 1064956 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_266239, ?_⟩
      change (2 : ZMod 160808357) ^ 604 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_3859400569 : Nat.Prime 3859400569 := by
  apply a172125_lucas 3859400569 7 [2, 2, 2, 3, 160808357]
  · decide
  · change (7 : ZMod 3859400569) ^ 3859400568 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 3859400569) ^ 1929700284 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 3859400569) ^ 1929700284 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 3859400569) ^ 1929700284 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (7 : ZMod 3859400569) ^ 1286466856 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_160808357, ?_⟩
      change (7 : ZMod 3859400569) ^ 24 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_20925669885119 : Nat.Prime 20925669885119 := by
  apply a172125_lucas 20925669885119 17 [2, 2711, 3859400569]
  · decide
  · change (17 : ZMod 20925669885119) ^ 20925669885118 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (17 : ZMod 20925669885119) ^ 10462834942559 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2711, ?_⟩
      change (17 : ZMod 20925669885119) ^ 7718801138 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3859400569, ?_⟩
      change (17 : ZMod 20925669885119) ^ 5422 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_829 : Nat.Prime 829 := by norm_num

private theorem a172125_prime_3410507 : Nat.Prime 3410507 := by
  apply a172125_lucas 3410507 2 [2, 11, 11, 17, 829]
  · decide
  · change (2 : ZMod 3410507) ^ 3410506 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 3410507) ^ 1705253 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (2 : ZMod 3410507) ^ 310046 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (2 : ZMod 3410507) ^ 310046 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_17, ?_⟩
      change (2 : ZMod 3410507) ^ 200618 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_829, ?_⟩
      change (2 : ZMod 3410507) ^ 4114 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_22828003511039 : Nat.Prime 22828003511039 := by
  apply a172125_lucas 22828003511039 11 [2, 11, 19, 67, 239, 3410507]
  · decide
  · change (11 : ZMod 22828003511039) ^ 22828003511038 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 22828003511039) ^ 11414001755519 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (11 : ZMod 22828003511039) ^ 2075273046458 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_19, ?_⟩
      change (11 : ZMod 22828003511039) ^ 1201473869002 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_67, ?_⟩
      change (11 : ZMod 22828003511039) ^ 340716470314 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_239, ?_⟩
      change (11 : ZMod 22828003511039) ^ 95514659042 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3410507, ?_⟩
      change (11 : ZMod 22828003511039) ^ 6693434 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_3643 : Nat.Prime 3643 := by norm_num

private theorem a172125_prime_9277 : Nat.Prime 9277 := by norm_num

private theorem a172125_prime_55663 : Nat.Prime 55663 := by
  apply a172125_lucas 55663 3 [2, 3, 9277]
  · decide
  · change (3 : ZMod 55663) ^ 55662 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 55663) ^ 27831 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (3 : ZMod 55663) ^ 18554 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_9277, ?_⟩
      change (3 : ZMod 55663) ^ 6 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_193 : Nat.Prime 193 := by norm_num

private theorem a172125_prime_117731 : Nat.Prime 117731 := by
  apply a172125_lucas 117731 2 [2, 5, 61, 193]
  · decide
  · change (2 : ZMod 117731) ^ 117730 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 117731) ^ 58865 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (2 : ZMod 117731) ^ 23546 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_61, ?_⟩
      change (2 : ZMod 117731) ^ 1930 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_193, ?_⟩
      change (2 : ZMod 117731) ^ 610 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_47747057117759 : Nat.Prime 47747057117759 := by
  apply a172125_lucas 47747057117759 17 [2, 3643, 55663, 117731]
  · decide
  · change (17 : ZMod 47747057117759) ^ 47747057117758 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (17 : ZMod 47747057117759) ^ 23873528558879 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3643, ?_⟩
      change (17 : ZMod 47747057117759) ^ 13106521306 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_55663, ?_⟩
      change (17 : ZMod 47747057117759) ^ 857788066 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_117731, ?_⟩
      change (17 : ZMod 47747057117759) ^ 405560618 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_42019 : Nat.Prime 42019 := by
  apply a172125_lucas 42019 2 [2, 3, 47, 149]
  · decide
  · change (2 : ZMod 42019) ^ 42018 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 42019) ^ 21009 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 42019) ^ 14006 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_47, ?_⟩
      change (2 : ZMod 42019) ^ 894 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_149, ?_⟩
      change (2 : ZMod 42019) ^ 282 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_420191 : Nat.Prime 420191 := by
  apply a172125_lucas 420191 7 [2, 5, 42019]
  · decide
  · change (7 : ZMod 420191) ^ 420190 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 420191) ^ 210095 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (7 : ZMod 420191) ^ 84038 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_42019, ?_⟩
      change (7 : ZMod 420191) ^ 10 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_887 : Nat.Prime 887 := by norm_num

private theorem a172125_prime_319321 : Nat.Prime 319321 := by
  apply a172125_lucas 319321 17 [2, 2, 2, 3, 3, 5, 887]
  · decide
  · change (17 : ZMod 319321) ^ 319320 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (17 : ZMod 319321) ^ 159660 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (17 : ZMod 319321) ^ 159660 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (17 : ZMod 319321) ^ 159660 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (17 : ZMod 319321) ^ 106440 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (17 : ZMod 319321) ^ 106440 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (17 : ZMod 319321) ^ 63864 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_887, ?_⟩
      change (17 : ZMod 319321) ^ 360 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_91964449 : Nat.Prime 91964449 := by
  apply a172125_lucas 91964449 7 [2, 2, 2, 2, 2, 3, 3, 319321]
  · decide
  · change (7 : ZMod 91964449) ^ 91964448 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 91964449) ^ 45982224 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 91964449) ^ 45982224 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 91964449) ^ 45982224 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 91964449) ^ 45982224 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 91964449) ^ 45982224 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (7 : ZMod 91964449) ^ 30654816 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (7 : ZMod 91964449) ^ 30654816 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_319321, ?_⟩
      change (7 : ZMod 91964449) ^ 288 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_77285267579519 : Nat.Prime 77285267579519 := by
  apply a172125_lucas 77285267579519 41 [2, 420191, 91964449]
  · decide
  · change (41 : ZMod 77285267579519) ^ 77285267579518 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (41 : ZMod 77285267579519) ^ 38642633789759 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_420191, ?_⟩
      change (41 : ZMod 77285267579519) ^ 183928898 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_91964449, ?_⟩
      change (41 : ZMod 77285267579519) ^ 840382 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_757 : Nat.Prime 757 := by norm_num

private theorem a172125_prime_13627 : Nat.Prime 13627 := by
  apply a172125_lucas 13627 2 [2, 3, 3, 757]
  · decide
  · change (2 : ZMod 13627) ^ 13626 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 13627) ^ 6813 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 13627) ^ 4542 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 13627) ^ 4542 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_757, ?_⟩
      change (2 : ZMod 13627) ^ 18 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_9293 : Nat.Prime 9293 := by norm_num

private theorem a172125_prime_18587 : Nat.Prime 18587 := by
  apply a172125_lucas 18587 2 [2, 9293]
  · decide
  · change (2 : ZMod 18587) ^ 18586 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 18587) ^ 9293 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_9293, ?_⟩
      change (2 : ZMod 18587) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1784353 : Nat.Prime 1784353 := by
  apply a172125_lucas 1784353 15 [2, 2, 2, 2, 2, 3, 18587]
  · decide
  · change (15 : ZMod 1784353) ^ 1784352 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (15 : ZMod 1784353) ^ 892176 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (15 : ZMod 1784353) ^ 892176 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (15 : ZMod 1784353) ^ 892176 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (15 : ZMod 1784353) ^ 892176 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (15 : ZMod 1784353) ^ 892176 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (15 : ZMod 1784353) ^ 594784 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_18587, ?_⟩
      change (15 : ZMod 1784353) ^ 96 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_243153783311 : Nat.Prime 243153783311 := by
  apply a172125_lucas 243153783311 17 [2, 5, 13627, 1784353]
  · decide
  · change (17 : ZMod 243153783311) ^ 243153783310 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (17 : ZMod 243153783311) ^ 121576891655 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (17 : ZMod 243153783311) ^ 48630756662 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13627, ?_⟩
      change (17 : ZMod 243153783311) ^ 17843530 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1784353, ?_⟩
      change (17 : ZMod 243153783311) ^ 136270 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_257256702743039 : Nat.Prime 257256702743039 := by
  apply a172125_lucas 257256702743039 23 [2, 23, 23, 243153783311]
  · decide
  · change (23 : ZMod 257256702743039) ^ 257256702743038 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (23 : ZMod 257256702743039) ^ 128628351371519 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23, ?_⟩
      change (23 : ZMod 257256702743039) ^ 11185074032306 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23, ?_⟩
      change (23 : ZMod 257256702743039) ^ 11185074032306 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_243153783311, ?_⟩
      change (23 : ZMod 257256702743039) ^ 1058 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1877 : Nat.Prime 1877 := by norm_num

private theorem a172125_prime_7873 : Nat.Prime 7873 := by norm_num

private theorem a172125_prime_1973 : Nat.Prime 1973 := by norm_num

private theorem a172125_prime_382763 : Nat.Prime 382763 := by
  apply a172125_lucas 382763 2 [2, 97, 1973]
  · decide
  · change (2 : ZMod 382763) ^ 382762 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 382763) ^ 191381 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_97, ?_⟩
      change (2 : ZMod 382763) ^ 3946 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1973, ?_⟩
      change (2 : ZMod 382763) ^ 194 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_24107944793 : Nat.Prime 24107944793 := by
  apply a172125_lucas 24107944793 3 [2, 2, 2, 7873, 382763]
  · decide
  · change (3 : ZMod 24107944793) ^ 24107944792 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 24107944793) ^ 12053972396 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 24107944793) ^ 12053972396 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 24107944793) ^ 12053972396 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7873, ?_⟩
      change (3 : ZMod 24107944793) ^ 3062104 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_382763, ?_⟩
      change (3 : ZMod 24107944793) ^ 62984 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_5339572260422399 : Nat.Prime 5339572260422399 := by
  apply a172125_lucas 5339572260422399 23 [2, 59, 1877, 24107944793]
  · decide
  · change (23 : ZMod 5339572260422399) ^ 5339572260422398 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (23 : ZMod 5339572260422399) ^ 2669786130211199 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_59, ?_⟩
      change (23 : ZMod 5339572260422399) ^ 90501224752922 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1877, ?_⟩
      change (23 : ZMod 5339572260422399) ^ 2844737485574 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_24107944793, ?_⟩
      change (23 : ZMod 5339572260422399) ^ 221486 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_199 : Nat.Prime 199 := by norm_num

private theorem a172125_prime_84377 : Nat.Prime 84377 := by
  apply a172125_lucas 84377 3 [2, 2, 2, 53, 199]
  · decide
  · change (3 : ZMod 84377) ^ 84376 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 84377) ^ 42188 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 84377) ^ 42188 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 84377) ^ 42188 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_53, ?_⟩
      change (3 : ZMod 84377) ^ 1592 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_199, ?_⟩
      change (3 : ZMod 84377) ^ 424 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1213 : Nat.Prime 1213 := by norm_num

private theorem a172125_prime_313 : Nat.Prime 313 := by norm_num

private theorem a172125_prime_582181 : Nat.Prime 582181 := by
  apply a172125_lucas 582181 2 [2, 2, 3, 5, 31, 313]
  · decide
  · change (2 : ZMod 582181) ^ 582180 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 582181) ^ 291090 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 582181) ^ 291090 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 582181) ^ 194060 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (2 : ZMod 582181) ^ 116436 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_31, ?_⟩
      change (2 : ZMod 582181) ^ 18780 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_313, ?_⟩
      change (2 : ZMod 582181) ^ 1860 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_66381441983 : Nat.Prime 66381441983 := by
  apply a172125_lucas 66381441983 5 [2, 47, 1213, 582181]
  · decide
  · change (5 : ZMod 66381441983) ^ 66381441982 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 66381441983) ^ 33190720991 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_47, ?_⟩
      change (5 : ZMod 66381441983) ^ 1412371106 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1213, ?_⟩
      change (5 : ZMod 66381441983) ^ 54725014 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_582181, ?_⟩
      change (5 : ZMod 66381441983) ^ 114022 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_2788020563287 : Nat.Prime 2788020563287 := by
  apply a172125_lucas 2788020563287 3 [2, 3, 7, 66381441983]
  · decide
  · change (3 : ZMod 2788020563287) ^ 2788020563286 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 2788020563287) ^ 1394010281643 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (3 : ZMod 2788020563287) ^ 929340187762 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7, ?_⟩
      change (3 : ZMod 2788020563287) ^ 398288651898 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_66381441983, ?_⟩
      change (3 : ZMod 2788020563287) ^ 42 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_470489622136934399 : Nat.Prime 470489622136934399 := by
  apply a172125_lucas 470489622136934399 29 [2, 84377, 2788020563287]
  · decide
  · change (29 : ZMod 470489622136934399) ^ 470489622136934398 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (29 : ZMod 470489622136934399) ^ 235244811068467199 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_84377, ?_⟩
      change (29 : ZMod 470489622136934399) ^ 5576041126574 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2788020563287, ?_⟩
      change (29 : ZMod 470489622136934399) ^ 168754 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_11927 : Nat.Prime 11927 := by
  apply a172125_lucas 11927 5 [2, 67, 89]
  · decide
  · change (5 : ZMod 11927) ^ 11926 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 11927) ^ 5963 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_67, ?_⟩
      change (5 : ZMod 11927) ^ 178 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_89, ?_⟩
      change (5 : ZMod 11927) ^ 134 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_439 : Nat.Prime 439 := by norm_num

private theorem a172125_prime_587 : Nat.Prime 587 := by norm_num

private theorem a172125_prime_10716421099 : Nat.Prime 10716421099 := by
  apply a172125_lucas 10716421099 3 [2, 3, 29, 239, 439, 587]
  · decide
  · change (3 : ZMod 10716421099) ^ 10716421098 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 10716421099) ^ 5358210549 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (3 : ZMod 10716421099) ^ 3572140366 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_29, ?_⟩
      change (3 : ZMod 10716421099) ^ 369531762 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_239, ?_⟩
      change (3 : ZMod 10716421099) ^ 44838582 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_439, ?_⟩
      change (3 : ZMod 10716421099) ^ 24410982 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_587, ?_⟩
      change (3 : ZMod 10716421099) ^ 18256254 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_40422340385429 : Nat.Prime 40422340385429 := by
  apply a172125_lucas 40422340385429 2 [2, 2, 23, 41, 10716421099]
  · decide
  · change (2 : ZMod 40422340385429) ^ 40422340385428 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 40422340385429) ^ 20211170192714 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 40422340385429) ^ 20211170192714 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23, ?_⟩
      change (2 : ZMod 40422340385429) ^ 1757493060236 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_41, ?_⟩
      change (2 : ZMod 40422340385429) ^ 985910741108 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_10716421099, ?_⟩
      change (2 : ZMod 40422340385429) ^ 3772 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_51104428900363238399 : Nat.Prime 51104428900363238399 := by
  apply a172125_lucas 51104428900363238399 19 [2, 53, 11927, 40422340385429]
  · decide
  · change (19 : ZMod 51104428900363238399) ^ 51104428900363238398 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (19 : ZMod 51104428900363238399) ^ 25552214450181619199 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_53, ?_⟩
      change (19 : ZMod 51104428900363238399) ^ 964234507554023366 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11927, ?_⟩
      change (19 : ZMod 51104428900363238399) ^ 4284768080855474 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_40422340385429, ?_⟩
      change (19 : ZMod 51104428900363238399) ^ 1264262 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_102208857800726476799 : Nat.Prime 102208857800726476799 := by
  apply a172125_lucas 102208857800726476799 19 [2, 51104428900363238399]
  · decide
  · change (19 : ZMod 102208857800726476799) ^ 102208857800726476798 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (19 : ZMod 102208857800726476799) ^ 51104428900363238399 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_51104428900363238399, ?_⟩
      change (19 : ZMod 102208857800726476799) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_229 : Nat.Prime 229 := by norm_num

private theorem a172125_prime_5417 : Nat.Prime 5417 := by norm_num

private theorem a172125_prime_8060497 : Nat.Prime 8060497 := by
  apply a172125_lucas 8060497 15 [2, 2, 2, 2, 3, 31, 5417]
  · decide
  · change (15 : ZMod 8060497) ^ 8060496 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (15 : ZMod 8060497) ^ 4030248 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (15 : ZMod 8060497) ^ 4030248 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (15 : ZMod 8060497) ^ 4030248 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (15 : ZMod 8060497) ^ 4030248 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (15 : ZMod 8060497) ^ 2686832 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_31, ?_⟩
      change (15 : ZMod 8060497) ^ 260016 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5417, ?_⟩
      change (15 : ZMod 8060497) ^ 1488 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_150203 : Nat.Prime 150203 := by
  apply a172125_lucas 150203 2 [2, 13, 53, 109]
  · decide
  · change (2 : ZMod 150203) ^ 150202 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 150203) ^ 75101 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13, ?_⟩
      change (2 : ZMod 150203) ^ 11554 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_53, ?_⟩
      change (2 : ZMod 150203) ^ 2834 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_109, ?_⟩
      change (2 : ZMod 150203) ^ 1378 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_131093273123 : Nat.Prime 131093273123 := by
  apply a172125_lucas 131093273123 2 [2, 7, 31, 2011, 150203]
  · decide
  · change (2 : ZMod 131093273123) ^ 131093273122 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 131093273123) ^ 65546636561 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7, ?_⟩
      change (2 : ZMod 131093273123) ^ 18727610446 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_31, ?_⟩
      change (2 : ZMod 131093273123) ^ 4228815262 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2011, ?_⟩
      change (2 : ZMod 131093273123) ^ 65188102 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_150203, ?_⟩
      change (2 : ZMod 131093273123) ^ 872774 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_483958036105479935999 : Nat.Prime 483958036105479935999 := by
  apply a172125_lucas 483958036105479935999 31 [2, 229, 8060497, 131093273123]
  · decide
  · change (31 : ZMod 483958036105479935999) ^ 483958036105479935998 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (31 : ZMod 483958036105479935999) ^ 241979018052739967999 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_229, ?_⟩
      change (31 : ZMod 483958036105479935999) ^ 2113353869456244262 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_8060497, ?_⟩
      change (31 : ZMod 483958036105479935999) ^ 60040719090334 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_131093273123, ?_⟩
      change (31 : ZMod 483958036105479935999) ^ 3691707626 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_457 : Nat.Prime 457 := by norm_num

private theorem a172125_prime_986207 : Nat.Prime 986207 := by
  apply a172125_lucas 986207 5 [2, 13, 83, 457]
  · decide
  · change (5 : ZMod 986207) ^ 986206 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 986207) ^ 493103 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13, ?_⟩
      change (5 : ZMod 986207) ^ 75862 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_83, ?_⟩
      change (5 : ZMod 986207) ^ 11882 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_457, ?_⟩
      change (5 : ZMod 986207) ^ 2158 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_421 : Nat.Prime 421 := by norm_num

private theorem a172125_prime_6197 : Nat.Prime 6197 := by norm_num

private theorem a172125_prime_336621041 : Nat.Prime 336621041 := by
  apply a172125_lucas 336621041 3 [2, 2, 2, 2, 5, 7, 97, 6197]
  · decide
  · change (3 : ZMod 336621041) ^ 336621040 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 336621041) ^ 168310520 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 336621041) ^ 168310520 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 336621041) ^ 168310520 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 336621041) ^ 168310520 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (3 : ZMod 336621041) ^ 67324208 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7, ?_⟩
      change (3 : ZMod 336621041) ^ 48088720 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_97, ?_⟩
      change (3 : ZMod 336621041) ^ 3470320 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_6197, ?_⟩
      change (3 : ZMod 336621041) ^ 54320 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_659103998279 : Nat.Prime 659103998279 := by
  apply a172125_lucas 659103998279 11 [2, 11, 89, 336621041]
  · decide
  · change (11 : ZMod 659103998279) ^ 659103998278 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 659103998279) ^ 329551999139 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (11 : ZMod 659103998279) ^ 59918545298 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_89, ?_⟩
      change (11 : ZMod 659103998279) ^ 7405662902 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_336621041, ?_⟩
      change (11 : ZMod 659103998279) ^ 1958 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_554965566550919 : Nat.Prime 554965566550919 := by
  apply a172125_lucas 554965566550919 17 [2, 421, 659103998279]
  · decide
  · change (17 : ZMod 554965566550919) ^ 554965566550918 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (17 : ZMod 554965566550919) ^ 277482783275459 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_421, ?_⟩
      change (17 : ZMod 554965566550919) ^ 1318207996558 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_659103998279, ?_⟩
      change (17 : ZMod 554965566550919) ^ 842 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_104333526511572773 : Nat.Prime 104333526511572773 := by
  apply a172125_lucas 104333526511572773 2 [2, 2, 47, 554965566550919]
  · decide
  · change (2 : ZMod 104333526511572773) ^ 104333526511572772 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 104333526511572773) ^ 52166763255786386 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 104333526511572773) ^ 52166763255786386 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_47, ?_⟩
      change (2 : ZMod 104333526511572773) ^ 2219862266203676 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_554965566550919, ?_⟩
      change (2 : ZMod 104333526511572773) ^ 188 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_208667053023145547 : Nat.Prime 208667053023145547 := by
  apply a172125_lucas 208667053023145547 2 [2, 104333526511572773]
  · decide
  · change (2 : ZMod 208667053023145547) ^ 208667053023145546 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 208667053023145547) ^ 104333526511572773 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_104333526511572773, ?_⟩
      change (2 : ZMod 208667053023145547) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_53916693990528892723199999 : Nat.Prime 53916693990528892723199999 := by
  apply a172125_lucas 53916693990528892723199999 47 [2, 131, 986207, 208667053023145547]
  · decide
  · change (47 : ZMod 53916693990528892723199999) ^ 53916693990528892723199998 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (47 : ZMod 53916693990528892723199999) ^ 26958346995264446361599999 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_131, ?_⟩
      change (47 : ZMod 53916693990528892723199999) ^ 411577816721594600940458 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_986207, ?_⟩
      change (47 : ZMod 53916693990528892723199999) ^ 54670767892064133314 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_208667053023145547, ?_⟩
      change (47 : ZMod 53916693990528892723199999) ^ 258386234 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1471 : Nat.Prime 1471 := by norm_num

private theorem a172125_prime_1373 : Nat.Prime 1373 := by norm_num

private theorem a172125_prime_529979 : Nat.Prime 529979 := by
  apply a172125_lucas 529979 2 [2, 193, 1373]
  · decide
  · change (2 : ZMod 529979) ^ 529978 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 529979) ^ 264989 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_193, ?_⟩
      change (2 : ZMod 529979) ^ 2746 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1373, ?_⟩
      change (2 : ZMod 529979) ^ 386 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_20924440085561 : Nat.Prime 20924440085561 := by
  apply a172125_lucas 20924440085561 6 [2, 2, 2, 5, 11, 61, 1471, 529979]
  · decide
  · change (6 : ZMod 20924440085561) ^ 20924440085560 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (6 : ZMod 20924440085561) ^ 10462220042780 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (6 : ZMod 20924440085561) ^ 10462220042780 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (6 : ZMod 20924440085561) ^ 10462220042780 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (6 : ZMod 20924440085561) ^ 4184888017112 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (6 : ZMod 20924440085561) ^ 1902221825960 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_61, ?_⟩
      change (6 : ZMod 20924440085561) ^ 343023607960 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1471, ?_⟩
      change (6 : ZMod 20924440085561) ^ 14224636360 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_529979, ?_⟩
      change (6 : ZMod 20924440085561) ^ 39481640 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_28843 : Nat.Prime 28843 := by
  apply a172125_lucas 28843 2 [2, 3, 11, 19, 23]
  · decide
  · change (2 : ZMod 28843) ^ 28842 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 28843) ^ 14421 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 28843) ^ 9614 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11, ?_⟩
      change (2 : ZMod 28843) ^ 2622 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_19, ?_⟩
      change (2 : ZMod 28843) ^ 1518 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23, ?_⟩
      change (2 : ZMod 28843) ^ 1254 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_11909 : Nat.Prime 11909 := by
  apply a172125_lucas 11909 2 [2, 2, 13, 229]
  · decide
  · change (2 : ZMod 11909) ^ 11908 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 11909) ^ 5954 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 11909) ^ 5954 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13, ?_⟩
      change (2 : ZMod 11909) ^ 916 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_229, ?_⟩
      change (2 : ZMod 11909) ^ 52 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_23819 : Nat.Prime 23819 := by
  apply a172125_lucas 23819 2 [2, 11909]
  · decide
  · change (2 : ZMod 23819) ^ 23818 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 23819) ^ 11909 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_11909, ?_⟩
      change (2 : ZMod 23819) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_476381 : Nat.Prime 476381 := by
  apply a172125_lucas 476381 2 [2, 2, 5, 23819]
  · decide
  · change (2 : ZMod 476381) ^ 476380 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 476381) ^ 238190 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 476381) ^ 238190 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (2 : ZMod 476381) ^ 95276 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23819, ?_⟩
      change (2 : ZMod 476381) ^ 20 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_500502608147959 : Nat.Prime 500502608147959 := by
  apply a172125_lucas 500502608147959 3 [2, 3, 13, 467, 28843, 476381]
  · decide
  · change (3 : ZMod 500502608147959) ^ 500502608147958 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 500502608147959) ^ 250251304073979 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (3 : ZMod 500502608147959) ^ 166834202715986 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13, ?_⟩
      change (3 : ZMod 500502608147959) ^ 38500200626766 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_467, ?_⟩
      change (3 : ZMod 500502608147959) ^ 1071740060274 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_28843, ?_⟩
      change (3 : ZMod 500502608147959) ^ 17352654306 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_476381, ?_⟩
      change (3 : ZMod 500502608147959) ^ 1050635118 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_20945473673717965747415039999 : Nat.Prime 20945473673717965747415039999 := by
  apply a172125_lucas 20945473673717965747415039999 29 [2, 20924440085561, 500502608147959]
  · decide
  · change (29 : ZMod 20945473673717965747415039999) ^ 20945473673717965747415039998 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (29 : ZMod 20945473673717965747415039999) ^ 10472736836858982873707519999 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_20924440085561, ?_⟩
      change (29 : ZMod 20945473673717965747415039999) ^ 1001005216295918 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_500502608147959, ?_⟩
      change (29 : ZMod 20945473673717965747415039999) ^ 41848880171122 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_709 : Nat.Prime 709 := by norm_num

private theorem a172125_prime_101 : Nat.Prime 101 := by norm_num

private theorem a172125_prime_3067 : Nat.Prime 3067 := by norm_num

private theorem a172125_prime_460051 : Nat.Prime 460051 := by
  apply a172125_lucas 460051 2 [2, 3, 5, 5, 3067]
  · decide
  · change (2 : ZMod 460051) ^ 460050 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 460051) ^ 230025 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 460051) ^ 153350 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (2 : ZMod 460051) ^ 92010 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (2 : ZMod 460051) ^ 92010 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3067, ?_⟩
      change (2 : ZMod 460051) ^ 150 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_2531 : Nat.Prime 2531 := by norm_num

private theorem a172125_prime_20249 : Nat.Prime 20249 := by
  apply a172125_lucas 20249 3 [2, 2, 2, 2531]
  · decide
  · change (3 : ZMod 20249) ^ 20248 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 20249) ^ 10124 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 20249) ^ 10124 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 20249) ^ 10124 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2531, ?_⟩
      change (3 : ZMod 20249) ^ 8 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_40499 : Nat.Prime 40499 := by
  apply a172125_lucas 40499 2 [2, 20249]
  · decide
  · change (2 : ZMod 40499) ^ 40498 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 40499) ^ 20249 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_20249, ?_⟩
      change (2 : ZMod 40499) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_124493927 : Nat.Prime 124493927 := by
  apply a172125_lucas 124493927 5 [2, 29, 53, 40499]
  · decide
  · change (5 : ZMod 124493927) ^ 124493926 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (5 : ZMod 124493927) ^ 62246963 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_29, ?_⟩
      change (5 : ZMod 124493927) ^ 4292894 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_53, ?_⟩
      change (5 : ZMod 124493927) ^ 2348942 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_40499, ?_⟩
      change (5 : ZMod 124493927) ^ 3074 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1388310987993114481 : Nat.Prime 1388310987993114481 := by
  apply a172125_lucas 1388310987993114481 22 [2, 2, 2, 2, 3, 5, 101, 460051, 124493927]
  · decide
  · change (22 : ZMod 1388310987993114481) ^ 1388310987993114480 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (22 : ZMod 1388310987993114481) ^ 694155493996557240 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (22 : ZMod 1388310987993114481) ^ 694155493996557240 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (22 : ZMod 1388310987993114481) ^ 694155493996557240 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (22 : ZMod 1388310987993114481) ^ 694155493996557240 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (22 : ZMod 1388310987993114481) ^ 462770329331038160 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (22 : ZMod 1388310987993114481) ^ 277662197598622896 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_101, ?_⟩
      change (22 : ZMod 1388310987993114481) ^ 13745653346466480 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_460051, ?_⟩
      change (22 : ZMod 1388310987993114481) ^ 3017732790480 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_124493927, ?_⟩
      change (22 : ZMod 1388310987993114481) ^ 11151636240 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_139772373649170779718119 : Nat.Prime 139772373649170779718119 := by
  apply a172125_lucas 139772373649170779718119 7 [2, 71, 709, 1388310987993114481]
  · decide
  · change (7 : ZMod 139772373649170779718119) ^ 139772373649170779718118 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (7 : ZMod 139772373649170779718119) ^ 69886186824585389859059 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_71, ?_⟩
      change (7 : ZMod 139772373649170779718119) ^ 1968624980974236334058 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_709, ?_⟩
      change (7 : ZMod 139772373649170779718119) ^ 197140160295022256302 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1388310987993114481, ?_⟩
      change (7 : ZMod 139772373649170779718119) ^ 100678 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1956813231088390916053667 : Nat.Prime 1956813231088390916053667 := by
  apply a172125_lucas 1956813231088390916053667 2 [2, 7, 139772373649170779718119]
  · decide
  · change (2 : ZMod 1956813231088390916053667) ^ 1956813231088390916053666 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 1956813231088390916053667) ^ 978406615544195458026833 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_7, ?_⟩
      change (2 : ZMod 1956813231088390916053667) ^ 279544747298341559436238 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_139772373649170779718119, ?_⟩
      change (2 : ZMod 1956813231088390916053667) ^ 14 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_236471 : Nat.Prime 236471 := by
  apply a172125_lucas 236471 11 [2, 5, 13, 17, 107]
  · decide
  · change (11 : ZMod 236471) ^ 236470 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 236471) ^ 118235 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (11 : ZMod 236471) ^ 47294 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13, ?_⟩
      change (11 : ZMod 236471) ^ 18190 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_17, ?_⟩
      change (11 : ZMod 236471) ^ 13910 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_107, ?_⟩
      change (11 : ZMod 236471) ^ 2210 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_3793 : Nat.Prime 3793 := by norm_num

private theorem a172125_prime_113 : Nat.Prime 113 := by norm_num

private theorem a172125_prime_337871 : Nat.Prime 337871 := by
  apply a172125_lucas 337871 14 [2, 5, 13, 23, 113]
  · decide
  · change (14 : ZMod 337871) ^ 337870 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (14 : ZMod 337871) ^ 168935 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (14 : ZMod 337871) ^ 67574 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13, ?_⟩
      change (14 : ZMod 337871) ^ 25990 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23, ?_⟩
      change (14 : ZMod 337871) ^ 14690 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_113, ?_⟩
      change (14 : ZMod 337871) ^ 2990 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_233130991 : Nat.Prime 233130991 := by
  apply a172125_lucas 233130991 6 [2, 3, 5, 23, 337871]
  · decide
  · change (6 : ZMod 233130991) ^ 233130990 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (6 : ZMod 233130991) ^ 116565495 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (6 : ZMod 233130991) ^ 77710330 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (6 : ZMod 233130991) ^ 46626198 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_23, ?_⟩
      change (6 : ZMod 233130991) ^ 10136130 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_337871, ?_⟩
      change (6 : ZMod 233130991) ^ 690 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_93732179979479 : Nat.Prime 93732179979479 := by
  apply a172125_lucas 93732179979479 13 [2, 53, 3793, 233130991]
  · decide
  · change (13 : ZMod 93732179979479) ^ 93732179979478 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (13 : ZMod 93732179979479) ^ 46866089989739 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_53, ?_⟩
      change (13 : ZMod 93732179979479) ^ 1768531697726 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3793, ?_⟩
      change (13 : ZMod 93732179979479) ^ 24711885046 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_233130991, ?_⟩
      change (13 : ZMod 93732179979479) ^ 402058 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_19838415892656730351 : Nat.Prime 19838415892656730351 := by
  apply a172125_lucas 19838415892656730351 11 [2, 3, 5, 5, 17, 83, 93732179979479]
  · decide
  · change (11 : ZMod 19838415892656730351) ^ 19838415892656730350 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 19838415892656730351) ^ 9919207946328365175 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (11 : ZMod 19838415892656730351) ^ 6612805297552243450 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (11 : ZMod 19838415892656730351) ^ 3967683178531346070 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (11 : ZMod 19838415892656730351) ^ 3967683178531346070 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_17, ?_⟩
      change (11 : ZMod 19838415892656730351) ^ 1166965640744513550 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_83, ?_⟩
      change (11 : ZMod 19838415892656730351) ^ 239017058947671450 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_93732179979479, ?_⟩
      change (11 : ZMod 19838415892656730351) ^ 211650 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_269 : Nat.Prime 269 := by norm_num

private theorem a172125_prime_683 : Nat.Prime 683 := by norm_num

private theorem a172125_prime_83071 : Nat.Prime 83071 := by
  apply a172125_lucas 83071 14 [2, 3, 3, 5, 13, 71]
  · decide
  · change (14 : ZMod 83071) ^ 83070 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (14 : ZMod 83071) ^ 41535 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (14 : ZMod 83071) ^ 27690 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (14 : ZMod 83071) ^ 27690 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (14 : ZMod 83071) ^ 16614 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13, ?_⟩
      change (14 : ZMod 83071) ^ 6390 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_71, ?_⟩
      change (14 : ZMod 83071) ^ 1170 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_3987409 : Nat.Prime 3987409 := by
  apply a172125_lucas 3987409 11 [2, 2, 2, 2, 3, 83071]
  · decide
  · change (11 : ZMod 3987409) ^ 3987408 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 3987409) ^ 1993704 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 3987409) ^ 1993704 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 3987409) ^ 1993704 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (11 : ZMod 3987409) ^ 1993704 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (11 : ZMod 3987409) ^ 1329136 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_83071, ?_⟩
      change (11 : ZMod 3987409) ^ 48 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_1594517010193 : Nat.Prime 1594517010193 := by
  apply a172125_lucas 1594517010193 10 [2, 2, 2, 2, 3, 3, 2777, 3987409]
  · decide
  · change (10 : ZMod 1594517010193) ^ 1594517010192 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (10 : ZMod 1594517010193) ^ 797258505096 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (10 : ZMod 1594517010193) ^ 797258505096 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (10 : ZMod 1594517010193) ^ 797258505096 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (10 : ZMod 1594517010193) ^ 797258505096 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (10 : ZMod 1594517010193) ^ 531505670064 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (10 : ZMod 1594517010193) ^ 531505670064 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2777, ?_⟩
      change (10 : ZMod 1594517010193) ^ 574186896 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3987409, ?_⟩
      change (10 : ZMod 1594517010193) ^ 399888 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_63780680407721 : Nat.Prime 63780680407721 := by
  apply a172125_lucas 63780680407721 3 [2, 2, 2, 5, 1594517010193]
  · decide
  · change (3 : ZMod 63780680407721) ^ 63780680407720 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 63780680407721) ^ 31890340203860 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 63780680407721) ^ 31890340203860 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (3 : ZMod 63780680407721) ^ 31890340203860 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_5, ?_⟩
      change (3 : ZMod 63780680407721) ^ 12756136081544 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1594517010193, ?_⟩
      change (3 : ZMod 63780680407721) ^ 40 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_127561360815443 : Nat.Prime 127561360815443 := by
  apply a172125_lucas 127561360815443 2 [2, 63780680407721]
  · decide
  · change (2 : ZMod 127561360815443) ^ 127561360815442 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 127561360815443) ^ 63780680407721 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_63780680407721, ?_⟩
      change (2 : ZMod 127561360815443) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_609348119602011297587 : Nat.Prime 609348119602011297587 := by
  apply a172125_lucas 609348119602011297587 2 [2, 13, 269, 683, 127561360815443]
  · decide
  · change (2 : ZMod 609348119602011297587) ^ 609348119602011297586 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 609348119602011297587) ^ 304674059801005648793 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_13, ?_⟩
      change (2 : ZMod 609348119602011297587) ^ 46872932277077792122 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_269, ?_⟩
      change (2 : ZMod 609348119602011297587) ^ 2265234645360636794 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_683, ?_⟩
      change (2 : ZMod 609348119602011297587) ^ 892164157543208342 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_127561360815443, ?_⟩
      change (2 : ZMod 609348119602011297587) ^ 4776902 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_2457086738434511623464029336738567547729689881482997 : Nat.Prime 2457086738434511623464029336738567547729689881482997 := by
  apply a172125_lucas 2457086738434511623464029336738567547729689881482997 2 [2, 2, 3, 83, 863, 236471, 19838415892656730351, 609348119602011297587]
  · decide
  · change (2 : ZMod 2457086738434511623464029336738567547729689881482997) ^ 2457086738434511623464029336738567547729689881482996 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 2457086738434511623464029336738567547729689881482997) ^ 1228543369217255811732014668369283773864844940741498 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2, ?_⟩
      change (2 : ZMod 2457086738434511623464029336738567547729689881482997) ^ 1228543369217255811732014668369283773864844940741498 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_3, ?_⟩
      change (2 : ZMod 2457086738434511623464029336738567547729689881482997) ^ 819028912811503874488009778912855849243229960494332 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_83, ?_⟩
      change (2 : ZMod 2457086738434511623464029336738567547729689881482997) ^ 29603454679933874981494329358295994550960119054012 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_863, ?_⟩
      change (2 : ZMod 2457086738434511623464029336738567547729689881482997) ^ 2847145699228866307606059486371457181610301137292 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_236471, ?_⟩
      change (2 : ZMod 2457086738434511623464029336738567547729689881482997) ^ 10390647218620937127444927017429484155476527276 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_19838415892656730351, ?_⟩
      change (2 : ZMod 2457086738434511623464029336738567547729689881482997) ^ 123854986795796139593932743864396 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_609348119602011297587, ?_⟩
      change (2 : ZMod 2457086738434511623464029336738567547729689881482997) ^ 4032320211374951829018296302908 ≠ 1
      reduce_mod_char
      decide

private theorem a172125_prime_9616119679400945438902492042208761893612639344198400289475059620249599999999 : Nat.Prime 9616119679400945438902492042208761893612639344198400289475059620249599999999 := by
  apply a172125_lucas 9616119679400945438902492042208761893612639344198400289475059620249599999999 61 [2, 1956813231088390916053667, 2457086738434511623464029336738567547729689881482997]
  · decide
  · change (61 : ZMod 9616119679400945438902492042208761893612639344198400289475059620249599999999) ^ 9616119679400945438902492042208761893612639344198400289475059620249599999998 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨a172125_prime_2, ?_⟩
      change (61 : ZMod 9616119679400945438902492042208761893612639344198400289475059620249599999999) ^ 4808059839700472719451246021104380946806319672099200144737529810124799999999 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_1956813231088390916053667, ?_⟩
      change (61 : ZMod 9616119679400945438902492042208761893612639344198400289475059620249599999999) ^ 4914173476869023246928058673477135095459379762965994 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨a172125_prime_2457086738434511623464029336738567547729689881482997, ?_⟩
      change (61 : ZMod 9616119679400945438902492042208761893612639344198400289475059620249599999999) ^ 3913626462176781832107334 ≠ 1
      reduce_mod_char
      decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a172125_R1.H1 := by
  intro n hn hmax
  interval_cases n
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 1 3 - 1 = 5 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_5
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 2 2 - 1 = 5 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_5
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 3 1 - 1 = 2 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_2
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 4 1 - 1 = 3 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_3
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 5 2 - 1 = 29 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_29
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 6 1 - 1 = 5 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_5
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 7 3 - 1 = 503 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_503
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 8 1 - 1 = 7 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_7
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 9 2 - 1 = 89 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_89
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 10 2 - 1 = 109 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_109
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 11 2 - 1 = 131 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_131
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 12 1 - 1 = 11 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_11
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 13 2 - 1 = 181 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_181
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 14 1 - 1 = 13 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_13
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 15 2 - 1 = 239 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_239
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 16 2 - 1 = 271 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_271
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 17 3 - 1 = 5813 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_5813
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 18 1 - 1 = 17 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_17
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 19 2 - 1 = 379 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_379
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 20 1 - 1 = 19 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_19
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 21 2 - 1 = 461 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_461
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 22 3 - 1 = 12143 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_12143
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 23 3 - 1 = 13799 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_13799
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 24 1 - 1 = 23 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_23
  · refine ⟨17, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 25 17 - 1 = 53916693990528892723199999 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_53916693990528892723199999
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 26 2 - 1 = 701 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_701
  · refine ⟨4, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 27 4 - 1 = 657719 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_657719
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 28 2 - 1 = 811 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_811
  · refine ⟨6, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 29 6 - 1 = 968330879 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_968330879
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 30 1 - 1 = 29 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_29
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 31 2 - 1 = 991 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_991
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 32 1 - 1 = 31 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_31
  · refine ⟨10, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 33 10 - 1 = 5339572260422399 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_5339572260422399
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 34 3 - 1 = 42839 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_42839
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 35 2 - 1 = 1259 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_1259
  · refine ⟨9, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 36 9 - 1 = 257256702743039 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_257256702743039
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 37 3 - 1 = 54833 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_54833
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 38 1 - 1 = 37 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_37
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 39 2 - 1 = 1559 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_1559
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 40 3 - 1 = 68879 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_68879
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 41 2 - 1 = 1721 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_1721
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 42 1 - 1 = 41 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_41
  · refine ⟨4, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 43 4 - 1 = 3916439 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_3916439
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 44 1 - 1 = 43 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_43
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 45 2 - 1 = 2069 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_2069
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 46 2 - 1 = 2161 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_2161
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 47 3 - 1 = 110543 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_110543
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 48 1 - 1 = 47 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_47
  · refine ⟨4, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 49 4 - 1 = 6497399 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_6497399
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 50 2 - 1 = 2549 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_2549
  · refine ⟨8, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 51 8 - 1 = 77285267579519 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_77285267579519
  · refine ⟨7, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 52 7 - 1 = 1515397403519 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_1515397403519
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 53 2 - 1 = 2861 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_2861
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 54 1 - 1 = 53 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_53
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 55 2 - 1 = 3079 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_3079
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 56 2 - 1 = 3191 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_3191
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 57 3 - 1 = 195053 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_195053
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 58 3 - 1 = 205319 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_205319
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 59 2 - 1 = 3539 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_3539
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 60 1 - 1 = 59 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_59
  · refine ⟨11, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 61 11 - 1 = 102208857800726476799 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_102208857800726476799
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 62 1 - 1 = 61 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_61
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 63 3 - 1 = 262079 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_262079
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 64 2 - 1 = 4159 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_4159
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 65 2 - 1 = 4289 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_4289
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 66 2 - 1 = 4421 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_4421
  · refine ⟨5, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 67 5 - 1 = 1562389079 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_1562389079
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 68 1 - 1 = 67 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_67
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 69 3 - 1 = 342929 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_342929
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 70 2 - 1 = 4969 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_4969
  · refine ⟨11, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 71 11 - 1 = 483958036105479935999 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_483958036105479935999
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 72 1 - 1 = 71 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_71
  · refine ⟨4, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 73 4 - 1 = 30791399 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_30791399
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 74 1 - 1 = 73 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_73
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 75 3 - 1 = 438899 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_438899
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 76 2 - 1 = 5851 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_5851
  · refine ⟨7, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 77 7 - 1 = 20925669885119 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_20925669885119
  · refine ⟨7, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 78 7 - 1 = 22828003511039 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_22828003511039
  · refine ⟨5, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 79 5 - 1 = 3484127519 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_3484127519
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 80 1 - 1 = 79 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_79
  · refine ⟨4, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 81 4 - 1 = 46308023 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_46308023
  · refine ⟨38, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 82 38 - 1 = 9616119679400945438902492042208761893612639344198400289475059620249599999999 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_9616119679400945438902492042208761893612639344198400289475059620249599999999
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 83 2 - 1 = 6971 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_6971
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 84 1 - 1 = 83 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_83
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 85 2 - 1 = 7309 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_7309
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 86 2 - 1 = 7481 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_7481
  · refine ⟨7, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 87 7 - 1 = 47747057117759 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_47747057117759
  · refine ⟨9, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 88 9 - 1 = 470489622136934399 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_470489622136934399
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 89 2 - 1 = 8009 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_8009
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 90 1 - 1 = 89 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_89
  · refine ⟨4, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 91 4 - 1 = 73188023 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_73188023
  · refine ⟨4, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 92 4 - 1 = 76405079 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_76405079
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 93 2 - 1 = 8741 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_8741
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 94 2 - 1 = 8929 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_8929
  · refine ⟨4, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 95 4 - 1 = 86694719 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_86694719
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 96 2 - 1 = 9311 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_9311
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 97 3 - 1 = 941093 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_941093
  · refine ⟨1, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 98 1 - 1 = 97 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_97
  · refine ⟨14, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 99 14 - 1 = 20945473673717965747415039999 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_20945473673717965747415039999
  · refine ⟨2, by decide, ?_⟩
    rw [show OMA.S_oeis_a172125.block 100 2 - 1 = 10099 by
      norm_num [OMA.S_oeis_a172125.block, Finset.prod_range_succ]]
    exact a172125_prime_10099
