import Mathlib

/-!
Count finite dependent choices over a bounded family of degree lists.

This separate candidate is not yet reviewed or compiled. It does not change
any frozen verification request. Its hypotheses expose the factor counts,
index count, and degree-sum bound needed for the container construction;
it proves the intervening dependent-family cardinality estimate.
-/

namespace FiniteDependentFamilyCount

universe u v w

/-- A tuple with one choice from each degree-indexed factor family. -/
def Choices (A : ℕ → Type u) : List ℕ → Type u
  | [] => PUnit
  | q :: l => A q × Choices A l

theorem choices_finite (A : ℕ → Type u) [∀ q, Finite (A q)] (l : List ℕ) :
    Finite (Choices A l) := by
  induction l with
  | nil =>
      change Finite PUnit
      infer_instance
  | cons q l ih =>
      let _ : Finite (Choices A l) := ih
      change Finite (A q × Choices A l)
      infer_instance

/-- Multiplying the individual factor counts adds their degree exponents. -/
theorem card_choices_le (A : ℕ → Type u) [∀ q, Finite (A q)] (c : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (l : List ℕ) (hl : ∀ q ∈ l, 2 ≤ q) :
    Nat.card (Choices A l) ≤ 2 ^ (c * l.sum) := by
  revert hl
  induction l with
  | nil =>
      intro hl
      simp [Choices]
  | cons q l ih =>
      intro hl
      have hq : 2 ≤ q := hl q (by simp)
      have htail : ∀ a ∈ l, 2 ≤ a := by
        intro a ha
        exact hl a (by simp only [List.mem_cons]; exact Or.inr ha)
      have hrest := ih htail
      calc
        Nat.card (Choices A (q :: l)) =
            Nat.card (A q) * Nat.card (Choices A l) := by
          simp only [Choices, Nat.card_prod]
        _ ≤ 2 ^ (c * q) * 2 ^ (c * l.sum) := Nat.mul_le_mul (hA q hq) hrest
        _ = 2 ^ (c * (q :: l).sum) := by
          rw [← pow_add, List.sum_cons, Nat.mul_add]

/-- A finite dependent sum with uniformly bounded fibers injects into the
index type times `Fin M`. No uniform choice of fiber identifications is assumed. -/
theorem card_sigma_le_const (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] (M : ℕ)
    (hβ : ∀ i, Nat.card (β i) ≤ M) :
    Nat.card (Sigma β) ≤ Nat.card ι * M := by
  classical
  let _ : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite (β i)
  have hsize (i : ι) : Fintype.card (β i) ≤ M := by
    simpa only [Nat.card_eq_fintype_card] using hβ i
  let encode (i : ι) (b : β i) : Fin M :=
    ⟨(Fintype.equivFin (β i) b).val,
      Nat.lt_of_lt_of_le (Fintype.equivFin (β i) b).isLt (hsize i)⟩
  let code : Sigma β → ι × Fin M := fun x => (x.1, encode x.1 x.2)
  have hcode : Function.Injective code := by
    rintro ⟨i, b⟩ ⟨j, d⟩ heq
    have hij : i = j := congrArg Prod.fst heq
    subst j
    have hbd : b = d := by
      apply (Fintype.equivFin (β i)).injective
      apply Fin.ext
      have hval := congrArg (fun z : ι × Fin M => z.2.val) heq
      exact hval
    subst d
    rfl
  simpa only [Nat.card_prod, Nat.card_fin] using
    (Nat.card_le_card_of_injective code hcode)

/-- At most `2^n` degree lists, each with degree sum at most `n`, and
factor-family bounds `2^(c*q)` give at most `2^((c+1)*n)` actual choice tuples. -/
theorem card_indexed_choices_le (ι : Type u) (A : ℕ → Type v)
    [Finite ι] [∀ q, Finite (A q)] (l : ι → List ℕ) (c n : ℕ)
    (hι : Nat.card ι ≤ 2 ^ n)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (hpos : ∀ i q, q ∈ l i → 2 ≤ q)
    (hsum : ∀ i, (l i).sum ≤ n) :
    Nat.card (Σ i : ι, Choices A (l i)) ≤ 2 ^ ((c + 1) * n) := by
  let _ : ∀ i, Finite (Choices A (l i)) := fun i => choices_finite A (l i)
  have hfiber (i : ι) : Nat.card (Choices A (l i)) ≤ 2 ^ (c * n) := by
    calc
      _ ≤ 2 ^ (c * (l i).sum) := card_choices_le A c hA (l i) (hpos i)
      _ ≤ 2 ^ (c * n) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c (hsum i))
  calc
    Nat.card (Σ i : ι, Choices A (l i)) ≤ Nat.card ι * 2 ^ (c * n) :=
      card_sigma_le_const ι (fun i => Choices A (l i)) (2 ^ (c * n)) hfiber
    _ ≤ 2 ^ n * 2 ^ (c * n) := Nat.mul_le_mul_right _ hι
    _ = 2 ^ ((c + 1) * n) := by
      rw [← pow_add]
      congr 1
      ring

/-- Passing from the choice tuples to their canonical image cannot increase
the cardinality, even when different tuples build the same container. -/
theorem card_range_le (D : Type u) (T : Type v) [Finite D] (build : D → T) :
    Nat.card (Set.range build) ≤ Nat.card D := by
  let onto : D → Set.range build := fun d => ⟨build d, ⟨d, rfl⟩⟩
  have honto : Function.Surjective onto := by
    rintro ⟨t, d, hd⟩
    exact ⟨d, Subtype.ext hd⟩
  let _ : Finite (Set.range build) := Finite.of_surjective onto honto
  exact Nat.card_le_card_of_surjective onto honto

/-- The complete numerical bound for any canonical construction from the
indexed factor choices. This does not assume the image-cardinality conclusion. -/
theorem card_constructed_family_le (ι : Type u) (A : ℕ → Type v) (T : Type w)
    [Finite ι] [∀ q, Finite (A q)] (l : ι → List ℕ) (c n : ℕ)
    (hι : Nat.card ι ≤ 2 ^ n)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (hpos : ∀ i q, q ∈ l i → 2 ≤ q)
    (hsum : ∀ i, (l i).sum ≤ n)
    (build : (Σ i : ι, Choices A (l i)) → T) :
    Nat.card (Set.range build) ≤ 2 ^ ((c + 1) * n) := by
  let _ : ∀ i, Finite (Choices A (l i)) := fun i => choices_finite A (l i)
  exact (card_range_le (Σ i : ι, Choices A (l i)) T build).trans
    (card_indexed_choices_le ι A l c n hι hA hpos hsum)

end FiniteDependentFamilyCount
