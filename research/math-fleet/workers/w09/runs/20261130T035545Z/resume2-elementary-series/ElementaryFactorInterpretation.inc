
/-!
Interpret the elementary-layer data as an actual elementary abelian quotient,
and identify the stored dimension with the explicit prime-field module rank.
-/

namespace ElementaryNormalSeries

universe u
variable {G : Type u} [Group G]

/-- The lower subgroup inside the upper subgroup has exactly the same elements. -/
def lowerInsideEquiv {L K : Subgroup G} (hLK : L ≤ K) :
    (L.comap K.subtype) ≃ L := {
  toFun := fun x => ⟨x.1.1, x.property⟩
  invFun := fun x => ⟨⟨x.1, hLK x.property⟩, x.property⟩
  left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv := fun x => by apply Subtype.ext; rfl
}

theorem ElementaryLayer.factor_normal {L K : Subgroup G}
    (layer : ElementaryLayer L K) : (L.comap K.subtype).Normal :=
  LargeOrbitTransport.normal_comap_explicit K.subtype L layer.lower_normal

theorem mul_right_cancel_of_pos (a b c : ℕ) (hc : 0 < c)
    (h : a * c = b * c) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact (ne_of_lt (mul_lt_mul_of_pos_right hab hc)) h
  · exact (ne_of_lt (mul_lt_mul_of_pos_right hba hc)) h.symm

/-- The prime-power order belongs to the actual quotient, not just a label. -/
theorem ElementaryLayer.factor_card [Finite G] {L K : Subgroup G}
    (layer : ElementaryLayer L K) :
    Nat.card (K ⧸ L.comap K.subtype) = layer.prime ^ layer.dimension := by
  have hinside : Nat.card (L.comap K.subtype) = Nat.card L :=
    Nat.card_congr (lowerInsideEquiv layer.lower_le_upper)
  have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (L.comap K.subtype)
  rw [hinside] at hquot
  apply mul_right_cancel_of_pos _ _ (Nat.card L) (card_pos (G := L))
  calc
    Nat.card (K ⧸ L.comap K.subtype) * Nat.card L = Nat.card K := hquot.symm
    _ = Nat.card L * layer.prime ^ layer.dimension := layer.card_eq
    _ = layer.prime ^ layer.dimension * Nat.card L := Nat.mul_comm _ _

theorem ElementaryLayer.factor_commutative {L K : Subgroup G}
    (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ a b : K ⧸ L.comap K.subtype, a * b = b * a := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro a b
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (L.comap K.subtype) a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (L.comap K.subtype) b
  let π := QuotientGroup.mk' (L.comap K.subtype)
  have hmem : x * y * x⁻¹ * y⁻¹ ∈ L.comap K.subtype := by
    change (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ L
    exact layer.commutator_mem x x.property y y.property
  have hzero : π (x * y * x⁻¹ * y⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff (x * y * x⁻¹ * y⁻¹)).2 hmem
  have hcomm : π x * π y * (π x)⁻¹ * (π y)⁻¹ = 1 := by
    simpa only [map_mul, map_inv] using hzero
  change π x * π y = π y * π x
  calc
    π x * π y = (π x * π y * (π x)⁻¹ * (π y)⁻¹) * (π y * π x) := by group
    _ = 1 * (π y * π x) := by rw [hcomm]
    _ = π y * π x := one_mul _

theorem ElementaryLayer.factor_power {L K : Subgroup G}
    (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ a : K ⧸ L.comap K.subtype, a ^ layer.prime = 1 := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (L.comap K.subtype) a
  have hmem : x ^ layer.prime ∈ L.comap K.subtype := by
    change (x : G) ^ layer.prime ∈ L
    exact layer.power_mem x x.property
  have hzero : (QuotientGroup.mk' (L.comap K.subtype)) (x ^ layer.prime) = 1 :=
    (QuotientGroup.eq_one_iff (x ^ layer.prime)).2 hmem
  simpa only [map_pow] using hzero

theorem exponent_le_of_power_le (p a b : ℕ) (hp : 2 ≤ p)
    (hpow : p ^ a ≤ p ^ b) : a ≤ b := by
  by_contra hnot
  have hba : b + 1 ≤ a := by omega
  have hbad : p ^ (b + 1) ≤ p ^ b :=
    (Nat.pow_le_pow_right (by omega) hba).trans hpow
  have hpositive : 0 < p ^ b := pow_pos (by omega) b
  have hdouble := Nat.mul_le_mul_left (p ^ b) hp
  rw [pow_succ] at hbad
  omega

/-- The actual rank of the canonical prime-field module on the factor. -/
noncomputable def ElementaryLayer.factorDimension {L K : Subgroup G}
    (layer : ElementaryLayer L K) : ℕ :=
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  primeDimension layer.prime layer.factor_commutative layer.factor_power

theorem ElementaryLayer.factorDimension_eq [Finite G] {L K : Subgroup G}
    (layer : ElementaryLayer L K) : layer.factorDimension = layer.dimension := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  have hrank : Nat.card (K ⧸ L.comap K.subtype) =
      layer.prime ^ layer.factorDimension :=
    card_eq_pow_primeDimension layer.prime layer.factor_commutative layer.factor_power
  have heq : layer.prime ^ layer.factorDimension =
      layer.prime ^ layer.dimension := hrank.symm.trans layer.factor_card
  apply le_antisymm
  · exact exponent_le_of_power_le _ _ _ layer.prime_is_prime.two_le (le_of_eq heq)
  · exact exponent_le_of_power_le _ _ _ layer.prime_is_prime.two_le (le_of_eq heq.symm)

end ElementaryNormalSeries
