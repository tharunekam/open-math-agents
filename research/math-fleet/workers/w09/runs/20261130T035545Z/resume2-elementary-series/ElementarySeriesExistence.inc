
/-!
Recursive construction through actual finite soluble quotients.
No elementary-series or quantitative generator existence premise is supplied.
-/

namespace ElementaryNormalSeries

universe u
variable {G : Type u} [Group G]

/-- The bottom elementary section is built from the actual subgroup supplied
by the soluble-group existence theorem and the explicit prime-field rank. -/
noncomputable def layerOfElementaryNormal [Finite G]
    (N : Subgroup G) (hN : N.Normal) (hN_ne : N ≠ ⊥)
    (p : ℕ) [Fact p.Prime]
    (hcomm : ∀ a b : N, a * b = b * a) (hpow : ∀ a : N, a ^ p = 1) :
    ElementaryLayer (⊥ : Subgroup G) N := by
  let d := primeDimension p hcomm hpow
  have hcard : Nat.card N = p ^ d := card_eq_pow_primeDimension p hcomm hpow
  have hNnt : Nontrivial N := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    exact hN_ne
  letI : Nontrivial N := hNnt
  have hcardN : 1 < Nat.card N := by
    letI : Fintype N := Fintype.ofFinite N
    simpa only [Nat.card_eq_fintype_card] using
      (Fintype.one_lt_card : 1 < Fintype.card N)
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    have hcard1 : Nat.card N = 1 := by simpa only [hd0, pow_zero] using hcard
    omega
  exact {
    lower_normal := normal_bot_explicit
    upper_normal := hN
    lower_le_upper := bot_le
    prime := p
    prime_is_prime := Fact.out
    dimension := d
    dimension_pos := hd
    commutator_mem := by
      intro a ha b hb
      change a * b * a⁻¹ * b⁻¹ = 1
      have hab : a * b = b * a :=
        congrArg (fun z : N => (z : G)) (hcomm ⟨a, ha⟩ ⟨b, hb⟩)
      rw [hab]
      group
    power_mem := by
      intro a ha
      change a ^ p = 1
      exact congrArg (fun z : N => (z : G)) (hpow ⟨a, ha⟩)
    card_eq := by simpa only [card_bot, Nat.one_mul] using hcard
  }

theorem quotient_card_lt [Finite G] (N : Subgroup G) [N.Normal] (hN_ne : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  have hNnt : Nontrivial N := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    exact hN_ne
  letI : Nontrivial N := hNnt
  have hNcard : 2 ≤ Nat.card N := by
    letI : Fintype N := Fintype.ofFinite N
    have h : 1 < Nat.card N := by
      simpa only [Nat.card_eq_fintype_card] using
        (Fintype.one_lt_card : 1 < Fintype.card N)
    omega
  have hQpos : 0 < Nat.card (G ⧸ N) := card_pos
  have hGcard := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have hmul := Nat.mul_le_mul_left (Nat.card (G ⧸ N)) hNcard
  rw [← hGcard] at hmul
  omega

theorem comap_bot_quotient (N : Subgroup G) [N.Normal] :
    (⊥ : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N) = N := by
  ext g
  change ((g : G ⧸ N) = 1) ↔ g ∈ N
  exact QuotientGroup.eq_one_iff g

/-- The recursive construction uses the actual smaller quotient at every
step. No elementary-series existence premise is accepted. -/
theorem exists_chain_of_card :
    ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n →
      ∃ d q : ℕ, Nonempty (Chain (⊥ : Subgroup G) (⊤ : Subgroup G) d q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro G hGroup hFinite hSol hcard
      classical
      by_cases htriv : ∀ g : G, g = 1
      · have hbt : (⊥ : Subgroup G) = ⊤ := by
          apply le_antisymm le_top
          intro g hg
          change g = 1
          exact htriv g
        refine ⟨0, 1, ?_⟩
        rw [← hbt]
        exact ⟨Chain.refl ⊥ normal_bot_explicit⟩
      · push_neg at htriv
        obtain ⟨g, hg⟩ := htriv
        letI : Nontrivial G := ⟨⟨g, 1, hg⟩⟩
        obtain ⟨p, hp, N, hN, hN_ne, hcomm, hpow⟩ :=
          PrimitiveSolubleAction.exists_normal_elem_abelian (G := G)
            (inferInstance : Nontrivial G)
        letI : Fact p.Prime := hp
        letI : N.Normal := hN
        letI : Group.IsSolvable (G ⧸ N) :=
          Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective N)
        have hlt : Nat.card (G ⧸ N) < n := by
          rw [← hcard]
          exact quotient_card_lt N hN_ne
        obtain ⟨d, q, ⟨quotientChain⟩⟩ :=
          ih (Nat.card (G ⧸ N)) hlt (G ⧸ N) rfl
        let layer : ElementaryLayer (⊥ : Subgroup G) N :=
          layerOfElementaryNormal N hN hN_ne p hcomm hpow
        have lower : Chain (⊥ : Subgroup G) N layer.dimension
            (layer.prime ^ layer.dimension) := by
          simpa only [Nat.add_zero, Nat.mul_one] using
            Chain.step layer (Chain.refl ⊥ normal_bot_explicit)
        have upper : Chain N (⊤ : Subgroup G) d q := by
          simpa only [comap_bot_quotient, LargeOrbitTransport.comap_top_eq_top] using
            Chain.pullback (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
              quotientChain
        exact ⟨d + layer.dimension, q * layer.prime ^ layer.dimension,
          ⟨Chain.concat lower upper⟩⟩

/-- A full actual normal chain has product of section orders exactly the group
order and base-two dimension budget bounded by that same order. -/
theorem exists_elementary_chain [Finite G] [Group.IsSolvable G] :
    ∃ d : ℕ, Nonempty (Chain (⊥ : Subgroup G) (⊤ : Subgroup G) d (Nat.card G)) ∧
      2 ^ d ≤ Nat.card G := by
  obtain ⟨d, q, ⟨chain⟩⟩ := exists_chain_of_card (Nat.card G) G rfl
  have hq : q = Nat.card G := by
    have h := chain.card_eq
    simpa only [card_top, card_bot, Nat.one_mul] using h.symm
  refine ⟨d, ⟨hq ▸ chain⟩, ?_⟩
  simpa only [hq] using chain.two_pow_dimension_le

theorem dimension_le_of_two_pow_le (d b : ℕ) (hpow : 2 ^ d ≤ 2 ^ b) : d ≤ b := by
  by_contra hnot
  have hbd : b + 1 ≤ d := by omega
  have hbad : 2 ^ (b + 1) ≤ 2 ^ b :=
    (Nat.pow_le_pow_right (by omega) hbd).trans hpow
  have hpositive : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [pow_succ] at hbad
  omega

theorem exists_chain_of_dyadic_order [Finite G] [Group.IsSolvable G]
    (b : ℕ) (hcard : Nat.card G ≤ 2 ^ b) :
    ∃ d : ℕ, d ≤ b ∧
      Nonempty (Chain (⊥ : Subgroup G) (⊤ : Subgroup G) d (Nat.card G)) := by
  obtain ⟨d, hchain, hbudget⟩ := exists_elementary_chain (G := G)
  exact ⟨d, dimension_le_of_two_pow_le d b (hbudget.trans hcard), hchain⟩

/-- The coarse affine order input yields the required sum-of-dimensions budget.
It is not an induced-module generator estimate. -/
theorem exists_chain_of_affine_order_budget [Finite G] [Group.IsSolvable G]
    (m : ℕ) (hcard : Nat.card G ≤ 2 ^ (m * (m + 1))) :
    ∃ d : ℕ, d ≤ m * (m + 1) ∧
      Nonempty (Chain (⊥ : Subgroup G) (⊤ : Subgroup G) d (Nat.card G)) :=
  exists_chain_of_dyadic_order (m * (m + 1)) hcard

end ElementaryNormalSeries
