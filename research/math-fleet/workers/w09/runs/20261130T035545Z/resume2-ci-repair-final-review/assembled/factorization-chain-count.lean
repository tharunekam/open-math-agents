import Mathlib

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
    exact congrArg
      (fun z : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} => z.1) heq
  let _ : Finite {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} :=
    finite_bounded_positive_lists n
  let _ : Finite {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} :=
    Finite.of_injective toPositive hinjective
  exact (Nat.card_le_card_of_injective toPositive hinjective).trans
    (card_bounded_positive_lists_le n)

end FactorizationChainCount


/-!
Explicit expected types for all thirteen public factorization-chain theorems.
The private two-factor arithmetic lemma is a transitive source dependency.
Both public definitions used in theorem types are root-qualified throughout.
This fragment has not been compiled or kernel-checked in this session.
-/

namespace OMA.Research.FactorizationChainCount.Guards

theorem mem_endpoints_cons {a k : ℕ} {l : List ℕ} :
    k ∈ _root_.FactorizationChainCount.endpoints (a :: l) ↔
      k = a ∨ ∃ t ∈ _root_.FactorizationChainCount.endpoints l, a + t = k :=
  _root_.FactorizationChainCount.mem_endpoints_cons (a := a) (k := k) (l := l)

theorem head_mem_endpoints (a : ℕ) (l : List ℕ) :
    a ∈ _root_.FactorizationChainCount.endpoints (a :: l) :=
  _root_.FactorizationChainCount.head_mem_endpoints a l

theorem head_le_of_mem_endpoints {a k : ℕ} {l : List ℕ}
    (hk : k ∈ _root_.FactorizationChainCount.endpoints (a :: l)) : a ≤ k :=
  _root_.FactorizationChainCount.head_le_of_mem_endpoints
    (a := a) (k := k) (l := l) hk

theorem endpoint_pos (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) {k : ℕ}
    (hk : k ∈ _root_.FactorizationChainCount.endpoints l) : 0 < k :=
  _root_.FactorizationChainCount.endpoint_pos l hl hk

theorem endpoint_le_sum (l : List ℕ) :
    ∀ {k : ℕ}, k ∈ _root_.FactorizationChainCount.endpoints l → k ≤ l.sum :=
  _root_.FactorizationChainCount.endpoint_le_sum l

theorem tail_endpoint_mem_of_cons_eq (a : ℕ) (l m : List ℕ)
    (hl : ∀ b ∈ l, 0 < b)
    (heq : _root_.FactorizationChainCount.endpoints (a :: l) =
      _root_.FactorizationChainCount.endpoints (a :: m))
    {k : ℕ} (hk : k ∈ _root_.FactorizationChainCount.endpoints l) :
    k ∈ _root_.FactorizationChainCount.endpoints m :=
  _root_.FactorizationChainCount.tail_endpoint_mem_of_cons_eq a l m hl heq hk

theorem endpoints_injective_on_positive (l : List ℕ) :
    ∀ m : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ m, 0 < a) →
      _root_.FactorizationChainCount.endpoints l =
        _root_.FactorizationChainCount.endpoints m → l = m :=
  _root_.FactorizationChainCount.endpoints_injective_on_positive l

theorem endpoint_mem_of_code_eq {n : ℕ} (l m : List ℕ)
    (hl : ∀ a ∈ l, 0 < a) (hsum : l.sum ≤ n)
    (heq : _root_.FactorizationChainCount.endpointCode n l =
      _root_.FactorizationChainCount.endpointCode n m) {k : ℕ}
    (hk : k ∈ _root_.FactorizationChainCount.endpoints l) :
    k ∈ _root_.FactorizationChainCount.endpoints m :=
  _root_.FactorizationChainCount.endpoint_mem_of_code_eq
    (n := n) l m hl hsum heq hk

theorem endpointCode_injective_on_bounded_positive_lists (n : ℕ) :
    Function.Injective
      (fun l : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} =>
        _root_.FactorizationChainCount.endpointCode n l.1) :=
  _root_.FactorizationChainCount.endpointCode_injective_on_bounded_positive_lists n

theorem finite_bounded_positive_lists (n : ℕ) :
    Finite {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} :=
  _root_.FactorizationChainCount.finite_bounded_positive_lists n

theorem card_bounded_positive_lists_le (n : ℕ) :
    Nat.card {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} ≤ 2 ^ n :=
  _root_.FactorizationChainCount.card_bounded_positive_lists_le n

theorem sum_le_prod_of_two_le (l : List ℕ) (hl : ∀ a ∈ l, 2 ≤ a) :
    l.sum ≤ l.prod :=
  _root_.FactorizationChainCount.sum_le_prod_of_two_le l hl

theorem card_factorization_chains_le (n : ℕ) :
    Nat.card {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} ≤ 2 ^ n :=
  _root_.FactorizationChainCount.card_factorization_chains_le n

end OMA.Research.FactorizationChainCount.Guards


#print axioms _root_.FactorizationChainCount.mem_endpoints_cons
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.mem_endpoints_cons
#print axioms _root_.FactorizationChainCount.head_mem_endpoints
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.head_mem_endpoints
#print axioms _root_.FactorizationChainCount.head_le_of_mem_endpoints
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.head_le_of_mem_endpoints
#print axioms _root_.FactorizationChainCount.endpoint_pos
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.endpoint_pos
#print axioms _root_.FactorizationChainCount.endpoint_le_sum
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.endpoint_le_sum
#print axioms _root_.FactorizationChainCount.tail_endpoint_mem_of_cons_eq
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.tail_endpoint_mem_of_cons_eq
#print axioms _root_.FactorizationChainCount.endpoints_injective_on_positive
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.endpoints_injective_on_positive
#print axioms _root_.FactorizationChainCount.endpoint_mem_of_code_eq
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.endpoint_mem_of_code_eq
#print axioms _root_.FactorizationChainCount.endpointCode_injective_on_bounded_positive_lists
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.endpointCode_injective_on_bounded_positive_lists
#print axioms _root_.FactorizationChainCount.finite_bounded_positive_lists
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.finite_bounded_positive_lists
#print axioms _root_.FactorizationChainCount.card_bounded_positive_lists_le
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.card_bounded_positive_lists_le
#print axioms _root_.FactorizationChainCount.sum_le_prod_of_two_le
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.sum_le_prod_of_two_le
#print axioms _root_.FactorizationChainCount.card_factorization_chains_le
#print axioms _root_.OMA.Research.FactorizationChainCount.Guards.card_factorization_chains_le
