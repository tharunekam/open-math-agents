/-!
UNCOMPILED matching-to-history-choice transport. Append after FleetHostHistory.
A local matching assigns exactly its host's actual global tokens and returns
none elsewhere. Cardinalities and sums are transported exactly, not averaged
by assumption. No complete history or schedule is assumed.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetMatchingLift

def liftChoice {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (t : Token) : Option Destination :=
  if h : host t = u then some (f ⟨t, h⟩).val else none

/-- The lifted option is some y exactly when t is a current-host token and
its local matching image is y. -/
theorem liftChoice_eq_some_iff {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (t : Token) (y : Destination) :
    liftChoice host u D f t = some y ↔
      ∃ h : host t = u, (f ⟨t, h⟩).val = y := by
  classical
  by_cases ht : host t = u
  · constructor
    · intro h
      refine ⟨ht, ?_⟩
      simpa [liftChoice, ht] using h
    · rintro ⟨ht', hy⟩
      simpa [liftChoice, ht] using hy
  · simp [liftChoice, ht]

/-- Distinct local matchings give distinct global optional choices. -/
theorem liftChoice_injective {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination) :
    Function.Injective (liftChoice host u D) := by
  classical
  intro f g hfg
  apply Equiv.ext
  intro x
  apply Subtype.ext
  have h := congrFun hfg x.val
  simpa [liftChoice, x.property] using h

/-- Domain, off-host value, destination membership and injection on assigned
tokens. The destination-membership field is independent of label eligibility. -/
theorem liftChoice_structure {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D}) :
    (∀ t, (∃ y, liftChoice host u D f t = some y) ↔ host t = u) ∧
    (∀ t, host t ≠ u → liftChoice host u D f t = none) ∧
    (∀ t y, liftChoice host u D f t = some y → y ∈ D) ∧
    (∀ t t' y, liftChoice host u D f t = some y →
      liftChoice host u D f t' = some y → t = t') := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨y, hy⟩
      exact ((liftChoice_eq_some_iff host u D f t y).mp hy).choose
    · intro ht
      refine ⟨(f ⟨t, ht⟩).val, ?_⟩
      exact (liftChoice_eq_some_iff host u D f t _).mpr ⟨ht, rfl⟩
  · intro t ht
    simp [liftChoice, ht]
  · intro t y hy
    obtain ⟨ht, himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hy
    rw [← himage]
    exact (f ⟨t, ht⟩).property
  · intro t t' y hy hy'
    obtain ⟨ht, himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hy
    obtain ⟨ht', himage'⟩ := (liftChoice_eq_some_iff host u D f t' y).mp hy'
    have hsame : f ⟨t, ht⟩ = f ⟨t', ht'⟩ :=
      Subtype.ext (himage.trans himage'.symm)
    exact congrArg Subtype.val (f.injective hsame)

/-- Actual allowed and unused images remain allowed and unused after lifting. -/
theorem liftChoice_allowed_fresh {Token Host Guest Destination : Type*}
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination) (A used : Guest → Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (hlegal : ∀ x, (f x).val ∈ A (label x.val) ∧
      (f x).val ∉ used (label x.val)) :
    ∀ t y, liftChoice host u D f t = some y →
      y ∈ A (label t) ∧ y ∉ used (label t) := by
  classical
  intro t y hy
  obtain ⟨ht, himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hy
  rw [← himage]
  exact hlegal ⟨t, ht⟩

/-- Passing to the image pool preserves its exact cardinality, nonemptiness,
and every real finite test sum. -/
theorem lift_pool_card_sum {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (P : Finset ({t : Token // host t = u} ≃ {y : Destination // y ∈ D})) :
    (P.image (liftChoice host u D)).card = P.card ∧
    ((P.image (liftChoice host u D)).Nonempty ↔ P.Nonempty) ∧
    ∀ test : (Token → Option Destination) → ℝ,
      (∑ choice ∈ P.image (liftChoice host u D), test choice) =
        ∑ f ∈ P, test (liftChoice host u D f) := by
  classical
  have hinj := liftChoice_injective host u D
  refine ⟨Finset.card_image_of_injective P hinj, ?_, ?_⟩
  · constructor
    · rintro ⟨choice, hchoice⟩
      obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp hchoice
      exact ⟨f, hf⟩
    · rintro ⟨f, hf⟩
      exact ⟨liftChoice host u D f, Finset.mem_image.mpr ⟨f, hf, rfl⟩⟩
  · intro test
    exact Finset.sum_image hinj.injOn

/-- Concrete chosenDestinations membership is an actual local-token image. -/
theorem mem_chosen_destinations_iff
    {Token Host Guest Destination : Type*} [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (k : Guest) (y : Destination) :
    y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k ↔
      ∃ x : {t : Token // host t = u}, label x.val = k ∧ (f x).val = y := by
  classical
  constructor
  · intro hy
    obtain ⟨t, hk, ht, hchoice⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨ht', himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hchoice
    exact ⟨⟨t, ht⟩, hk, himage⟩
  · rintro ⟨x, hk, himage⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.val, hk, x.property,
      (liftChoice_eq_some_iff host u D f x.val y).mpr ⟨x.property, himage⟩⟩

/-- For every destination test set R, chosen-set cardinality is exactly the
number of local tokens carrying the label and landing in R. -/
theorem chosen_intersection_card_eq_local_count
    {Token Host Guest Destination : Type*} [Fintype Token] [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (k : Guest) (R : Finset Destination) :
    ((FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k) ∩ R).card =
      ((Finset.univ : Finset {t : Token // host t = u}).filter
        fun x => label x.val = k ∧ (f x).val ∈ R).card := by
  classical
  symm
  apply Finset.card_bij (fun x _ => (f x).val)
  · intro x hx
    obtain ⟨hk, hR⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_inter.mpr
      ⟨(mem_chosen_destinations_iff host label u D f k _).mpr ⟨x, hk, rfl⟩, hR⟩
  · intro x hx x' hx' heq
    exact f.injective (Subtype.ext heq)
  · intro y hy
    obtain ⟨hchosen, hR⟩ := Finset.mem_inter.mp hy
    obtain ⟨x, hk, himage⟩ :=
      (mem_chosen_destinations_iff host label u D f k y).mp hchosen
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, ?_⟩, himage⟩
    simpa only [himage] using hR

/-- Eligible chosen-destination weight is exactly local-token weight. Eligibility
is required only for tokens whose actual matching image is the fixed y; the
weight may be any real number. In H2, use eligible k := y ∈ A k. -/
theorem weighted_chosen_indicator_eq_local_sum
    {Token Host Guest Destination : Type*}
    [Fintype Token] [Fintype Guest] [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (y : Destination) (weight : Guest → ℝ)
    (eligible : Guest → Prop) [DecidablePred eligible]
    (hlegal : ∀ x, (f x).val = y → eligible (label x.val)) :
    (∑ k, if eligible k ∧
      y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k
      then weight k else 0) =
    ∑ x : {t : Token // host t = u}, if (f x).val = y then weight (label x.val) else 0 := by
  classical
  by_cases hyD : y ∈ D
  · let x0 : {t : Token // host t = u} := f.symm ⟨y, hyD⟩
    have himage0 : (f x0).val = y := by
      exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hyD⟩)
    have hunique : ∀ x, (f x).val = y → x = x0 := by
      intro x hxy
      exact f.injective (Subtype.ext (hxy.trans himage0.symm))
    have hchosen0 : y ∈ FleetHostHistory.chosenDestinations
        host label u (liftChoice host u D f) (label x0.val) :=
      (mem_chosen_destinations_iff host label u D f (label x0.val) y).mpr
        ⟨x0, rfl, himage0⟩
    have hleft : (∑ k, if eligible k ∧
        y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k
        then weight k else 0) = weight (label x0.val) := by
      calc
        _ = (if eligible (label x0.val) ∧
            y ∈ FleetHostHistory.chosenDestinations host label u
              (liftChoice host u D f) (label x0.val)
            then weight (label x0.val) else 0) := by
          apply Finset.sum_eq_single_of_mem (label x0.val) (Finset.mem_univ _)
          intro k hk hne
          apply if_neg
          rintro ⟨helig, hchosen⟩
          obtain ⟨x, hlabel, hxy⟩ :=
            (mem_chosen_destinations_iff host label u D f k y).mp hchosen
          have hxx0 := hunique x hxy
          subst x
          exact hne hlabel.symm
        _ = weight (label x0.val) := if_pos ⟨hlegal x0 himage0, hchosen0⟩
    have hright : (∑ x : {t : Token // host t = u},
        if (f x).val = y then weight (label x.val) else 0) =
        weight (label x0.val) := by
      calc
        _ = (if (f x0).val = y then weight (label x0.val) else 0) := by
          apply Finset.sum_eq_single_of_mem x0 (Finset.mem_univ _)
          intro x hx hne
          exact if_neg (fun hxy => hne (hunique x hxy))
        _ = weight (label x0.val) := if_pos himage0
    exact hleft.trans hright.symm
  · have hnotimage : ∀ x, (f x).val ≠ y := by
      intro x hxy
      exact hyD (hxy ▸ (f x).property)
    have hleft : (∑ k, if eligible k ∧
        y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k
        then weight k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      apply if_neg
      rintro ⟨helig, hchosen⟩
      obtain ⟨x, hlabel, hxy⟩ :=
        (mem_chosen_destinations_iff host label u D f k y).mp hchosen
      exact hnotimage x hxy
    have hright : (∑ x : {t : Token // host t = u},
        if (f x).val = y then weight (label x.val) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact if_neg (hnotimage x)
    exact hleft.trans hright.symm

set_option maxHeartbeats 800000 in
/-- Direct original-H2-domain adapter. The input is only a pool of legal local
matchings; no schedule, completed embedding, or averaged count is assumed.
Its exact image pool has the same size and every real test sum, while each
lifted option assigns exactly the original omitted-leaf tokens at host u. -/
theorem h2_lift_pool_operations (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A used : Set.Icc 2 n → Finset (Fin n))
    (u : Fin n)
    (P : Finset
      ({t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u} ≃
        {y : Fin n // y ∈ D u}))
    (hlegal : ∀ f ∈ P, ∀ x,
      (f x).val ∈ A x.val.1 ∧ (f x).val ∉ used x.val.1) :
    (P.image (liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u))).card = P.card ∧
    ((P.image (liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u))).Nonempty ↔ P.Nonempty) ∧
    (∀ choice ∈ P.image (liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u)),
      (∀ t, (∃ y, choice t = some y) ↔ host t.1 t.2 = u) ∧
      (∀ t, host t.1 t.2 ≠ u → choice t = none) ∧
      (∀ t y, choice t = some y → y ∈ D u ∧ y ∈ A t.1 ∧ y ∉ used t.1) ∧
      (∀ t t' y, choice t = some y → choice t' = some y → t = t')) ∧
    ∀ test : ((Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Option (Fin n)) → ℝ,
      (∑ choice ∈ P.image (liftChoice
        (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
        u (D u)), test choice) =
      ∑ f ∈ P, test (liftChoice
        (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
        u (D u) f) := by
  classical
  let h : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n :=
    fun t => host t.1 t.2
  let label : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Set.Icc 2 n :=
    fun t => t.1
  have hpool := lift_pool_card_sum h u (D u) P
  refine ⟨hpool.1, hpool.2.1, ?_, hpool.2.2⟩
  intro choice hchoice
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hchoice
  have hstructure := liftChoice_structure h u (D u) f
  have hfresh := liftChoice_allowed_fresh h label u (D u) A used f (hlegal f hf)
  refine ⟨hstructure.1, hstructure.2.1, ?_, hstructure.2.2.2⟩
  intro t y hty
  exact ⟨hstructure.2.2.1 t y hty, hfresh t y hty⟩

end FleetMatchingLift

end
