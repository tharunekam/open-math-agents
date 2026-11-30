
namespace IteratedAffineContainers

open TranslationNormalizerAffine

universe u

/-- Coordinate conjugation composes in the same order as the equivalences. -/
theorem inCoordinates_trans {X Y Z : Type*}
    (a : X ≃ Y) (b : Y ≃ Z) (g : Equiv.Perm Z) :
    inCoordinates a (inCoordinates b g) = inCoordinates (a.trans b) g := by
  apply Equiv.ext
  intro x
  rfl

/-- Conjugating back through the inverse labelling recovers the permutation. -/
theorem inCoordinates_symm_cancel {X Y : Type*}
    (a : X ≃ Y) (g : Equiv.Perm X) :
    inCoordinates a (inCoordinates a.symm g) = g := by
  apply Equiv.ext
  intro x
  change a.symm (a (g (a.symm (a x)))) = g x
  simp only [a.symm_apply_apply]

/-- Membership in a labelled subgroup is equivalent to membership before labelling. -/
theorem inCoordinates_trans_mem_iff {X Y Z : Type*}
    (H : Subgroup (Equiv.Perm X)) (a : X ≃ Y) (b : Y ≃ Z) (g : Equiv.Perm Z) :
    inCoordinates b g ∈ H.map (inCoordinatesHom a.symm) ↔
      inCoordinates (a.trans b) g ∈ H := by
  constructor
  · rintro ⟨h, hh, heq⟩
    have hc := congrArg (inCoordinates a) heq
    change inCoordinates a (inCoordinates a.symm h) =
      inCoordinates a (inCoordinates b g) at hc
    rw [inCoordinates_symm_cancel, inCoordinates_trans] at hc
    rw [← hc]
    exact hh
  · intro h
    refine ⟨inCoordinates (a.trans b) g, h, ?_⟩
    apply inCoordinates_injective a
    change inCoordinates a (inCoordinates a.symm (inCoordinates (a.trans b) g)) =
      inCoordinates a (inCoordinates b g)
    rw [inCoordinates_symm_cancel, inCoordinates_trans]

/-- Remove the one fixed final chain labelling from a coverage statement. -/
theorem unlabel_coverage {n : ℕ} {α : Type*}
    (i : Index n) (e : Fin n ≃ α) (g : Equiv.Perm α)
    (h : inCoordinates e g ∈ container n i) :
    inCoordinates ((label i.1).trans e) g ∈ iterated i.1.1 i.2 :=
  (inCoordinates_trans_mem_iff (iterated i.1.1 i.2) (label i.1) e g).1 h

/-- Apply the fixed final labelling after a raw iterated-wreath coverage proof. -/
theorem label_coverage {n : ℕ} {α : Type*}
    (i : Index n) (e : Space i.1.1 ≃ α) (g : Equiv.Perm α)
    (h : inCoordinates e g ∈ iterated i.1.1 i.2) :
    inCoordinates ((label i.1).symm.trans e) g ∈ container n i := by
  refine ⟨inCoordinates e g, h, ?_⟩
  exact inCoordinates_trans (label i.1).symm e g

/--
Transported local and top containments, together with the actual transporter
equation, give containment in the concrete wreath subgroup under one equivalence.
-/
theorem product_coordinates_mem
    {α β γ X Y : Type*}
    (D : Subgroup (Equiv.Perm α)) (P : Subgroup (Equiv.Perm β))
    (Q : Subgroup (Equiv.Perm γ))
    (A : Subgroup (Equiv.Perm X)) (B : Subgroup (Equiv.Perm Y))
    (eP : X ≃ β) (eQ : Y ≃ γ) (e : (β × γ) ≃ α)
    (hP : ∀ p : P, inCoordinates eP (p : Equiv.Perm β) ∈ A)
    (hQ : ∀ q : Q, inCoordinates eQ (q : Equiv.Perm γ) ∈ B)
    (hLocal : ∀ g : D, ∃ q : Q, ∀ b : γ, ∃ p : P, ∀ x : β,
      (g : Equiv.Perm α) (e (x, b)) =
        e ((p : Equiv.Perm β) x, (q : Equiv.Perm γ) b))
    (g : D) :
    inCoordinates ((eP.prodCongr eQ).trans e) (g : Equiv.Perm α) ∈
      ConcreteWreathAction.wreath A B := by
  let E : (X × Y) ≃ α := (eP.prodCongr eQ).trans e
  obtain ⟨q, hq⟩ := hLocal g
  apply ConcreteWreathAction.mem_of_local_components A B
  refine ⟨⟨inCoordinates eQ (q : Equiv.Perm γ), hQ q⟩, ?_⟩
  intro y
  obtain ⟨p, hp⟩ := hq (eQ y)
  refine ⟨⟨inCoordinates eP (p : Equiv.Perm β), hP p⟩, ?_⟩
  intro x
  apply E.injective
  change E (inCoordinates E (g : Equiv.Perm α) (x, y)) =
    E (inCoordinates eP (p : Equiv.Perm β) x, inCoordinates eQ (q : Equiv.Perm γ) y)
  rw [inCoordinates_intertwines]
  change (g : Equiv.Perm α) (e (eP x, eQ y)) =
    e (eP (eP.symm ((p : Equiv.Perm β) (eP x))),
      eQ (eQ.symm ((q : Equiv.Perm γ) (eQ y))))
  rw [eP.apply_symm_apply, eQ.apply_symm_apply]
  exact hp (eP x)

/--
Every finite nonempty transitive soluble action is covered by the constructed
canonical family. The proof is strong induction on the actual degree; the
smaller quotient and the primitive bottom action are derived, not assumed.
-/
theorem covers_transitive_of_card (n : ℕ) :
    ∀ (α : Type u) [Fintype α] [Nonempty α]
      (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D],
      PrimitiveSolubleAction.IsTransitive D → Fintype.card α = n →
      ∃ (i : Index n) (e : Fin n ≃ α),
        ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ container n i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro α hfin hne D hsolv htrans hn
      classical
      letI : Fintype α := hfin
      letI : Nonempty α := hne
      letI : Group.IsSolvable D := hsolv
      let x₀ : α := Classical.choice hne
      by_cases hnt : Nontrivial α
      · letI : Nontrivial α := hnt
        obtain ⟨s, hInv, hMin, hBase, hPrim, hPsolv, hQtrans, hQsolv,
          hTwo, hQpos, hSmall, hProd⟩ :=
          MinimalBlockPrimitive.exists_minimal_soluble_primitive_decomposition D htrans x₀
        let β := BlockSystemCoordinates.Fiber s (BlockSystemCoordinates.block s x₀)
        let γ := Quotient s
        let P := BlockSystemCoordinates.baseImage D s hInv x₀
        let Q := BlockSystemCoordinates.quotientImage D s hInv
        letI : Finite β := BlockSystemCoordinates.fiber_finite s (BlockSystemCoordinates.block s x₀)
        letI : Nontrivial β := hBase
        letI : Fintype β := Fintype.ofFinite β
        letI : Finite γ := BlockSystemCoordinates.quotient_finite s
        letI : Fintype γ := Fintype.ofFinite γ
        letI : Nonempty γ := ⟨BlockSystemCoordinates.block s x₀⟩
        letI : Group.IsSolvable P := hPsolv
        letI : Group.IsSolvable Q := hQsolv
        obtain ⟨a, eP, ha⟩ := CanonicalAffineFamily.covers_primitive
          P hPrim (show β from ⟨x₀, rfl⟩) (Fintype.card β) rfl
        have hlt : Fintype.card γ < n := by
          simpa only [Nat.card_eq_fintype_card, hn] using hSmall
        obtain ⟨j, eQ, hj⟩ := ih (Fintype.card γ) hlt γ Q hQtrans rfl
        have hhead : 2 ≤ Fintype.card β := by
          simpa only [Nat.card_eq_fintype_card] using hTwo
        have hprod : Fintype.card β * Fintype.card γ = n := by
          simpa only [Nat.card_eq_fintype_card, hn] using hProd
        let l : Chain n := ⟨Fintype.card β :: j.1.1, by
          constructor
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hhead
            · exact j.1.2.1 q hq
          · simpa only [List.prod_cons, j.1.2.2] using hprod⟩
        let i : Index n := ⟨l, (a, j.2)⟩
        let eTail : Space j.1.1 ≃ γ := (label j.1).trans eQ
        have hTail : ∀ q : Q,
            inCoordinates eTail (q : Equiv.Perm γ) ∈ iterated j.1.1 j.2 := by
          intro q
          exact unlabel_coverage j eQ (q : Equiv.Perm γ) (hj q)
        let eRaw : Space l.1 ≃ α :=
          (eP.prodCongr eTail).trans (BlockSystemCoordinates.coordinates D s hInv x₀ htrans)
        have hRaw : ∀ g : D,
            inCoordinates eRaw (g : Equiv.Perm α) ∈ iterated i.1.1 i.2 := by
          intro g
          change inCoordinates eRaw (g : Equiv.Perm α) ∈
            ConcreteWreathAction.wreath (CanonicalAffineFamily.container (Fintype.card β) a)
              (iterated j.1.1 j.2)
          exact product_coordinates_mem D P Q
            (CanonicalAffineFamily.container (Fintype.card β) a) (iterated j.1.1 j.2)
            eP eTail (BlockSystemCoordinates.coordinates D s hInv x₀ htrans)
            ha hTail (BlockSystemCoordinates.uniform_transporter_equations D s hInv x₀ htrans) g
        refine ⟨i, (label i.1).symm.trans eRaw, ?_⟩
        intro g
        exact label_coverage i eRaw (g : Equiv.Perm α) (hRaw g)
      · letI : Subsingleton α := ⟨by
          intro x y
          by_contra hxy
          exact hnt ⟨⟨x, y, hxy⟩⟩⟩
        let e₀ : α ≃ PUnit := {
          toFun := fun _ => PUnit.unit
          invFun := fun _ => x₀
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
        }
        have hcard : Fintype.card α = 1 := by
          simpa using Fintype.card_congr e₀
        let l : Chain n := ⟨[], by
          constructor
          · intro q hq
            simp at hq
          · exact hcard.symm.trans hn⟩
        let i : Index n := ⟨l, PUnit.unit⟩
        let e : Fin n ≃ α := (Fintype.equivFinOfCardEq hn).symm
        refine ⟨i, e, ?_⟩
        intro g
        have hg : (g : Equiv.Perm α) = 1 := by
          apply Equiv.ext
          intro x
          exact Subsingleton.elim _ _
        change inCoordinatesHom e (g : Equiv.Perm α) ∈ container n i
        rw [hg, map_one]
        exact (container n i).one_mem

/-- Coverage at the action's own finite cardinality. -/
theorem covers_transitive {α : Type u} [Fintype α] [Nonempty α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (htrans : PrimitiveSolubleAction.IsTransitive D) :
    ∃ (i : Index (Fintype.card α)) (e : Fin (Fintype.card α) ≃ α),
      ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ container (Fintype.card α) i :=
  covers_transitive_of_card (Fintype.card α) α D htrans rfl

/-- The coverage interface also accepts `Finite` and uses `Nat.card`. -/
theorem covers_transitive_natCard {α : Type u} [Finite α] [Nonempty α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (htrans : PrimitiveSolubleAction.IsTransitive D) :
    ∃ (i : Index (Nat.card α)) (e : Fin (Nat.card α) ≃ α),
      ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ container (Nat.card α) i := by
  letI : Fintype α := Fintype.ofFinite α
  simpa only [Nat.card_eq_fintype_card] using covers_transitive D htrans

theorem family_covers_transitive {α : Type u} [Fintype α] [Nonempty α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (htrans : PrimitiveSolubleAction.IsTransitive D) (n : ℕ) (hn : Fintype.card α = n) :
    ∃ H ∈ family n, ∃ e : Fin n ≃ α,
      ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ H := by
  obtain ⟨i, e, hi⟩ := covers_transitive_of_card n α D htrans hn
  exact ⟨container n i, ⟨i, rfl⟩, e, hi⟩

/--
The actual finite canonical family has the exponential bound, soluble transitive
members, and coverage up to one equivalence for every nonempty degree-n action.
-/
theorem coarse_container_family (n : ℕ) :
    ∃ 𝓕 : Set (Subgroup (Equiv.Perm (Fin n))),
      Finite 𝓕 ∧ Nat.card 𝓕 ≤ 2 ^ (65 * n) ∧
      (∀ H ∈ 𝓕, Group.IsSolvable H ∧
        (∀ x y : Fin n, ∃ g : H, (g : Equiv.Perm (Fin n)) x = y)) ∧
      (∀ (α : Type u) [Fintype α] [Nonempty α]
        (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D],
        PrimitiveSolubleAction.IsTransitive D → Fintype.card α = n →
        ∃ H ∈ 𝓕, ∃ e : Fin n ≃ α,
          ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ H) := by
  refine ⟨family n, inferInstance, card_family_le n, family_properties n, ?_⟩
  intro α hfin hne D hsolv htrans hn
  letI : Fintype α := hfin
  letI : Nonempty α := hne
  letI : Group.IsSolvable D := hsolv
  exact family_covers_transitive D htrans n hn

end IteratedAffineContainers
