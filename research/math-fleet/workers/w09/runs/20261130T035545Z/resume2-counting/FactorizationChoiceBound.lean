import Mathlib

/-!
Standalone composition candidate. Neither this bundle nor its new composition
theorems have been kernel-checked. The structural construction and covering
property of affine/wreath containers are separate obligations.
-/

/-!
Encode positive lists of total sum at most n by n binary coordinates.
Ordered factorizations with every factor at least two then number at most 2^n.

Status: complete candidate source, not compiled or kernel-checked here.
This file is independent of the earlier frozen helper files and declares
no catalogue target.  It uses a recursive endpoint set, with no sorting,
composition-enumeration, or partial-sum library API.
-/

namespace FactorizationChainCount

/-- Positive partial sums, represented as a finite set. -/
def endpoints : List ℕ → Finset ℕ
  | [] => ∅
  | a :: l => insert a ((endpoints l).image (fun b => a + b))

theorem mem_endpoints_cons {a k : ℕ} {l : List ℕ} :
    k ∈ endpoints (a :: l) ↔ k = a ∨ ∃ t ∈ endpoints l, a + t = k := by
  simp only [endpoints, Finset.mem_insert, Finset.mem_image]

theorem head_mem_endpoints (a : ℕ) (l : List ℕ) : a ∈ endpoints (a :: l) := by
  exact mem_endpoints_cons.mpr (Or.inl rfl)

theorem head_le_of_mem_endpoints {a k : ℕ} {l : List ℕ}
    (hk : k ∈ endpoints (a :: l)) : a ≤ k := by
  rcases mem_endpoints_cons.mp hk with rfl | ⟨t, _ht, htk⟩
  · exact le_rfl
  · omega

theorem endpoint_pos (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) {k : ℕ}
    (hk : k ∈ endpoints l) : 0 < k := by
  cases l with
  | nil => simp [endpoints] at hk
  | cons a l =>
      exact lt_of_lt_of_le (hl a (by simp)) (head_le_of_mem_endpoints hk)

theorem endpoint_le_sum (l : List ℕ) :
    ∀ {k : ℕ}, k ∈ endpoints l → k ≤ l.sum := by
  induction l with
  | nil =>
      intro k hk
      simp [endpoints] at hk
  | cons a l ih =>
      intro k hk
      rcases mem_endpoints_cons.mp hk with rfl | ⟨t, ht, htk⟩
      · simp only [List.sum_cons]
        omega
      · have ht_le : t ≤ l.sum := ih ht
        simp only [List.sum_cons]
        omega

/-- Once the common positive head is removed, translation of endpoint sets
can be cancelled.  Positivity rules out confusing a tail endpoint with zero. -/
theorem tail_endpoint_mem_of_cons_eq (a : ℕ) (l m : List ℕ)
    (hl : ∀ b ∈ l, 0 < b) (heq : endpoints (a :: l) = endpoints (a :: m))
    {k : ℕ} (hk : k ∈ endpoints l) : k ∈ endpoints m := by
  have hkpos : 0 < k := endpoint_pos l hl hk
  have hlarge : a + k ∈ endpoints (a :: m) := by
    rw [← heq]
    exact mem_endpoints_cons.mpr (Or.inr ⟨k, hk, rfl⟩)
  rcases mem_endpoints_cons.mp hlarge with hzero | ⟨u, hu, huk⟩
  · omega
  · have hu_eq : u = k := by omega
    simpa only [hu_eq] using hu

/-- The endpoint set determines a positive list, including the empty list. -/
theorem endpoints_injective_on_positive (l : List ℕ) :
    ∀ m : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ m, 0 < a) →
      endpoints l = endpoints m → l = m := by
  induction l with
  | nil =>
      intro m _hl _hm heq
      cases m with
      | nil => rfl
      | cons b m =>
          have hb : b ∈ endpoints ([] : List ℕ) := by
            rw [heq]
            exact head_mem_endpoints b m
          simp [endpoints] at hb
  | cons a l ih =>
      intro m hl hm heq
      cases m with
      | nil =>
          have ha : a ∈ endpoints ([] : List ℕ) := by
            rw [← heq]
            exact head_mem_endpoints a l
          simp [endpoints] at ha
      | cons b m =>
          have hab : a ≤ b := head_le_of_mem_endpoints (a := a) (l := l) (by
            rw [heq]
            exact head_mem_endpoints b m)
          have hba : b ≤ a := head_le_of_mem_endpoints (a := b) (l := m) (by
            rw [← heq]
            exact head_mem_endpoints a l)
          have hab_eq : a = b := le_antisymm hab hba
          subst b
          have hl' : ∀ u ∈ l, 0 < u := by
            intro u hu
            exact hl u (by simp only [List.mem_cons]; exact Or.inr hu)
          have hm' : ∀ u ∈ m, 0 < u := by
            intro u hu
            exact hm u (by simp only [List.mem_cons]; exact Or.inr hu)
          have htail : endpoints l = endpoints m := by
            apply Finset.ext
            intro k
            constructor
            · exact tail_endpoint_mem_of_cons_eq a l m hl' heq
            · exact tail_endpoint_mem_of_cons_eq a m l hm' heq.symm
          exact congrArg (List.cons a) (ih m hl' hm' htail)

/-- The coordinate i records whether i+1 is an endpoint. -/
def endpointCode (n : ℕ) (l : List ℕ) : Fin n → Fin 2 :=
  fun i => if i.1 + 1 ∈ endpoints l then 1 else 0

theorem endpoint_mem_of_code_eq {n : ℕ} (l m : List ℕ)
    (hl : ∀ a ∈ l, 0 < a) (hsum : l.sum ≤ n)
    (heq : endpointCode n l = endpointCode n m) {k : ℕ}
    (hk : k ∈ endpoints l) : k ∈ endpoints m := by
  classical
  have hkpos : 0 < k := endpoint_pos l hl hk
  have hkle : k ≤ n := (endpoint_le_sum l hk).trans hsum
  let i : Fin n := ⟨k - 1, by omega⟩
  have hi : i.1 + 1 = k := by
    dsimp [i]
    omega
  have hvalue := congrFun heq i
  by_contra hnot
  have hbad : (1 : Fin 2) = 0 := by
    simpa [endpointCode, hi, hk, hnot] using hvalue
  have hbad_nat : (1 : ℕ) = 0 := congrArg Fin.val hbad
  omega

theorem endpointCode_injective_on_bounded_positive_lists (n : ℕ) :
    Function.Injective
      (fun l : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} =>
        endpointCode n l.1) := by
  intro l m heq
  apply Subtype.ext
  apply endpoints_injective_on_positive l.1 m.1 l.2.1 m.2.1
  apply Finset.ext
  intro k
  constructor
  · exact endpoint_mem_of_code_eq l.1 m.1 l.2.1 l.2.2 heq
  · exact endpoint_mem_of_code_eq m.1 l.1 m.2.1 m.2.2 heq.symm

theorem finite_bounded_positive_lists (n : ℕ) :
    Finite {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} :=
  Finite.of_injective _ (endpointCode_injective_on_bounded_positive_lists n)

/-- Positive lists of total sum at most n inject into n binary coordinates. -/
theorem card_bounded_positive_lists_le (n : ℕ) :
    Nat.card {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} ≤ 2 ^ n := by
  let code : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} → Fin n → Fin 2 :=
    fun l => endpointCode n l.1
  have hcode : Function.Injective code :=
    endpointCode_injective_on_bounded_positive_lists n
  let _ : Finite {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} :=
    finite_bounded_positive_lists n
  simpa only [Nat.card_fun, Nat.card_fin] using
    (Nat.card_le_card_of_injective code hcode)

/- The following two elementary inequalities follow the already written
   CoarseContainerArithmetic candidate, copied here to keep this file standalone. -/

private theorem add_le_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b := by
  let u := a - 2
  let v := b - 2
  have ha_eq : a = u + 2 := by
    dsimp [u]
    omega
  have hb_eq : b = v + 2 := by
    dsimp [v]
    omega
  rw [ha_eq, hb_eq]
  calc
    (u + 2) + (v + 2) ≤ (u + 2) + (v + 2) + (u * v + u + v) :=
      Nat.le_add_right _ _
    _ = (u + 2) * (v + 2) := by ring

theorem sum_le_prod_of_two_le (l : List ℕ) (hl : ∀ a ∈ l, 2 ≤ a) :
    l.sum ≤ l.prod := by
  revert hl
  induction l with
  | nil =>
      intro hl
      simp
  | cons a l ih =>
      intro hl
      have ha : 2 ≤ a := hl a (by simp)
      have htail : ∀ b ∈ l, 2 ≤ b := by
        intro b hb
        exact hl b (by simp only [List.mem_cons]; exact Or.inr hb)
      have ihl : l.sum ≤ l.prod := ih htail
      cases l with
      | nil => simp
      | cons b t =>
          have hb : 2 ≤ b := htail b (by simp)
          have hsum : 2 ≤ (b :: t).sum := by
            simp only [List.sum_cons]
            omega
          have hprod : 2 ≤ (b :: t).prod := hsum.trans ihl
          calc
            (a :: b :: t).sum = a + (b :: t).sum := by
              simp only [List.sum_cons]
            _ ≤ a + (b :: t).prod := Nat.add_le_add_left ihl a
            _ ≤ a * (b :: t).prod := add_le_mul_of_two_le a _ ha hprod
            _ = (a :: b :: t).prod := by simp only [List.prod_cons]

/-- The ordered degree chains required for the wreath-container count.
The empty list is allowed and has product one. The inequality also holds at n=0. -/
theorem card_factorization_chains_le (n : ℕ) :
    Nat.card {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} ≤ 2 ^ n := by
  let toPositive : {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} →
      {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} := fun l =>
    ⟨l.1, by
      constructor
      · intro a ha
        have htwo : 2 ≤ a := l.2.1 a ha
        omega
      · have hsum := sum_le_prod_of_two_le l.1 l.2.1
        simpa only [l.2.2] using hsum⟩
  have hinjective : Function.Injective toPositive := by
    intro l m heq
    apply Subtype.ext
    exact congrArg Subtype.val heq
  let _ : Finite {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} :=
    finite_bounded_positive_lists n
  let _ : Finite {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} :=
    Finite.of_injective toPositive hinjective
  exact (Nat.card_le_card_of_injective toPositive hinjective).trans
    (card_bounded_positive_lists_le n)

end FactorizationChainCount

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

/-!
Composition section for the standalone FactorizationChoiceBound bundle.
The bundle prepends the exact FactorizationChainCount and
FiniteDependentFamilyCount sources (with their single Mathlib imports removed).
This file alone is not a standalone compilation unit.
-/

namespace FactorizationChoiceBound

universe u v

/-- Ordered degree chains, with the empty chain retained at degree one. -/
def DegreeChains (n : ℕ) :=
  {l : List ℕ // (∀ q ∈ l, 2 ≤ q) ∧ l.prod = n}

theorem degree_chain_sum_le (n : ℕ) (l : DegreeChains n) : l.1.sum ≤ n := by
  simpa only [l.2.2] using
    (FactorizationChainCount.sum_le_prod_of_two_le l.1 l.2.1)

theorem finite_degree_chains (n : ℕ) : Finite (DegreeChains n) := by
  let _ : Finite {l : List ℕ // (∀ q ∈ l, 0 < q) ∧ l.sum ≤ n} :=
    FactorizationChainCount.finite_bounded_positive_lists n
  let encode : DegreeChains n →
      {l : List ℕ // (∀ q ∈ l, 0 < q) ∧ l.sum ≤ n} := fun l =>
    ⟨l.1, by
      constructor
      · intro q hq
        have htwo := l.2.1 q hq
        omega
      · exact degree_chain_sum_le n l⟩
  have hinj : Function.Injective encode := by
    intro l m heq
    apply Subtype.ext
    exact congrArg Subtype.val heq
  exact Finite.of_injective encode hinj

theorem card_degree_chains_le (n : ℕ) : Nat.card (DegreeChains n) ≤ 2 ^ n := by
  exact FactorizationChainCount.card_factorization_chains_le n

/-- A concrete dependent family of ordered factor choices. Its chain and
degree-sum bounds are proved, rather than supplied as extra hypotheses. -/
theorem card_chain_choices_le (A : ℕ → Type u) [∀ q, Finite (A q)] (n c : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q)) :
    Nat.card (Σ l : DegreeChains n, FiniteDependentFamilyCount.Choices A l.1) ≤
      2 ^ ((c + 1) * n) := by
  let _ : Finite (DegreeChains n) := finite_degree_chains n
  exact FiniteDependentFamilyCount.card_indexed_choices_le
    (DegreeChains n) A (fun l => l.1) c n (card_degree_chains_le n) hA
    (fun l => l.2.1) (degree_chain_sum_le n)

/-- Any fixed construction from the factor tuples has at most this many
distinct outputs; no multiplicity or coordinate-choice factor is required. -/
theorem card_chain_image_le (A : ℕ → Type u) (T : Type v)
    [∀ q, Finite (A q)] (n c : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (build : (Σ l : DegreeChains n, FiniteDependentFamilyCount.Choices A l.1) → T) :
    Nat.card (Set.range build) ≤ 2 ^ ((c + 1) * n) := by
  let _ : Finite (DegreeChains n) := finite_degree_chains n
  exact FiniteDependentFamilyCount.card_constructed_family_le
    (DegreeChains n) A T (fun l => l.1) c n (card_degree_chains_le n) hA
    (fun l => l.2.1) (degree_chain_sum_le n) build

/-- The exponent used by the proposed coarse-container construction. -/
theorem card_chain_image_le_65 (A : ℕ → Type u) (T : Type v)
    [∀ q, Finite (A q)] (n : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (64 * q))
    (build : (Σ l : DegreeChains n, FiniteDependentFamilyCount.Choices A l.1) → T) :
    Nat.card (Set.range build) ≤ 2 ^ (65 * n) := by
  simpa using card_chain_image_le A T n 64 hA build

end FactorizationChoiceBound
