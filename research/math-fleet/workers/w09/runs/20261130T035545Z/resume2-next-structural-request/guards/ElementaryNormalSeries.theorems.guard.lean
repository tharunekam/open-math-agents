/-!
Explicit expected types for all 31 public theorems in the frozen
ElementaryNormalSeries source, including its three exact dependencies.
No compilation or actual axiom result is asserted by this guard fragment.
-/

namespace OMA.Research.ElementaryNormalSeries.TheoremGuards

universe u v

theorem normal_comap_explicit {G : Type u} [Group G] {B : Type v} [Group B]
    (π : G →* B) (N : Subgroup B) (hN : N.Normal) :
    (N.comap π).Normal :=
  _root_.LargeOrbitTransport.normal_comap_explicit π N hN

theorem comap_top_eq_top {G : Type u} [Group G] {B : Type v} [Group B]
    (π : G →* B) : (⊤ : Subgroup B).comap π = ⊤ :=
  _root_.LargeOrbitTransport.comap_top_eq_top π

theorem exists_normal_elem_abelian {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : Nontrivial G) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup G),
      N.Normal ∧ N ≠ ⊥ ∧ (∀ x y : N, x * y = y * x) ∧ (∀ x : N, x ^ p = 1) :=
  _root_.PrimitiveSolubleAction.exists_normal_elem_abelian hG

theorem normal_bot_explicit {G : Type u} [Group G] :
    (⊥ : Subgroup G).Normal :=
  _root_.ElementaryNormalSeries.normal_bot_explicit (G := G)

theorem card_bot {G : Type u} [Group G] :
    Nat.card (⊥ : Subgroup G) = 1 :=
  _root_.ElementaryNormalSeries.card_bot (G := G)

theorem card_top {G : Type u} [Group G] :
    Nat.card (⊤ : Subgroup G) = Nat.card G :=
  _root_.ElementaryNormalSeries.card_top (G := G)

theorem card_pos {G : Type u} [Group G] [Finite G] :
    0 < Nat.card G :=
  _root_.ElementaryNormalSeries.card_pos (G := G)

theorem card_range_of_surjective {G : Type u} [Group G] {B : Type v} [Group B]
    (π : G →* B) (hπ : Function.Surjective π) :
    Nat.card π.range = Nat.card B :=
  _root_.ElementaryNormalSeries.card_range_of_surjective π hπ

theorem card_eq_target_mul_kernel {G : Type u} [Group G] {B : Type v} [Group B]
    (π : G →* B) (hπ : Function.Surjective π) :
    Nat.card G = Nat.card B * Nat.card π.ker :=
  _root_.ElementaryNormalSeries.card_eq_target_mul_kernel π hπ

theorem comapProjection_surjective {G : Type u} [Group G] {B : Type v} [Group B]
    (π : G →* B) (hπ : Function.Surjective π) (K : Subgroup B) :
    Function.Surjective (_root_.ElementaryNormalSeries.comapProjection π K) :=
  _root_.ElementaryNormalSeries.comapProjection_surjective π hπ K

theorem card_comap_of_surjective {G : Type u} [Group G] {B : Type v} [Group B]
    (π : G →* B) (hπ : Function.Surjective π) (K : Subgroup B) :
    Nat.card (K.comap π) = Nat.card K * Nat.card π.ker :=
  _root_.ElementaryNormalSeries.card_comap_of_surjective π hπ K

theorem card_eq_pow_primeDimension {G : Type u} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime]
    (hcomm : ∀ a b : G, a * b = b * a) (hpow : ∀ a : G, a ^ p = 1) :
    Nat.card G = p ^ _root_.ElementaryNormalSeries.primeDimension p hcomm hpow :=
  _root_.ElementaryNormalSeries.card_eq_pow_primeDimension p hcomm hpow

theorem chain_card_eq {G : Type u} [Group G] {L K : Subgroup G} {d q : ℕ}
    (chain : _root_.ElementaryNormalSeries.Chain L K d q) :
    Nat.card K = Nat.card L * q :=
  _root_.ElementaryNormalSeries.Chain.card_eq chain

theorem chain_two_pow_dimension_le {G : Type u} [Group G]
    {L K : Subgroup G} {d q : ℕ}
    (chain : _root_.ElementaryNormalSeries.Chain L K d q) : 2 ^ d ≤ q :=
  _root_.ElementaryNormalSeries.Chain.two_pow_dimension_le chain

theorem chain_lower_normal {G : Type u} [Group G] {L K : Subgroup G} {d q : ℕ}
    (chain : _root_.ElementaryNormalSeries.Chain L K d q) : L.Normal :=
  _root_.ElementaryNormalSeries.Chain.lower_normal chain

theorem chain_upper_normal {G : Type u} [Group G] {L K : Subgroup G} {d q : ℕ}
    (chain : _root_.ElementaryNormalSeries.Chain L K d q) : K.Normal :=
  _root_.ElementaryNormalSeries.Chain.upper_normal chain

theorem chain_lower_le_upper {G : Type u} [Group G] {L K : Subgroup G} {d q : ℕ}
    (chain : _root_.ElementaryNormalSeries.Chain L K d q) : L ≤ K :=
  _root_.ElementaryNormalSeries.Chain.lower_le_upper chain

theorem layer_factor_normal {G : Type u} [Group G] {L K : Subgroup G}
    (layer : _root_.ElementaryNormalSeries.ElementaryLayer L K) :
    (L.comap K.subtype).Normal :=
  _root_.ElementaryNormalSeries.ElementaryLayer.factor_normal layer

theorem mul_right_cancel_of_pos (a b c : ℕ) (hc : 0 < c)
    (h : a * c = b * c) : a = b :=
  _root_.ElementaryNormalSeries.mul_right_cancel_of_pos a b c hc h

theorem layer_factor_card {G : Type u} [Group G] [Finite G] {L K : Subgroup G}
    (layer : _root_.ElementaryNormalSeries.ElementaryLayer L K) :
    Nat.card (K ⧸ L.comap K.subtype) =
      (_root_.ElementaryNormalSeries.ElementaryLayer.prime layer) ^
        (_root_.ElementaryNormalSeries.ElementaryLayer.dimension layer) :=
  _root_.ElementaryNormalSeries.ElementaryLayer.factor_card layer

theorem layer_factor_commutative {G : Type u} [Group G] {L K : Subgroup G}
    (layer : _root_.ElementaryNormalSeries.ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal :=
      _root_.ElementaryNormalSeries.ElementaryLayer.factor_normal layer
    ∀ a b : K ⧸ L.comap K.subtype, a * b = b * a :=
  _root_.ElementaryNormalSeries.ElementaryLayer.factor_commutative layer

theorem layer_factor_power {G : Type u} [Group G] {L K : Subgroup G}
    (layer : _root_.ElementaryNormalSeries.ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal :=
      _root_.ElementaryNormalSeries.ElementaryLayer.factor_normal layer
    ∀ a : K ⧸ L.comap K.subtype,
      a ^ (_root_.ElementaryNormalSeries.ElementaryLayer.prime layer) = 1 :=
  _root_.ElementaryNormalSeries.ElementaryLayer.factor_power layer

theorem exponent_le_of_power_le (p a b : ℕ) (hp : 2 ≤ p)
    (hpow : p ^ a ≤ p ^ b) : a ≤ b :=
  _root_.ElementaryNormalSeries.exponent_le_of_power_le p a b hp hpow

theorem layer_factorDimension_eq {G : Type u} [Group G] [Finite G]
    {L K : Subgroup G}
    (layer : _root_.ElementaryNormalSeries.ElementaryLayer L K) :
    _root_.ElementaryNormalSeries.ElementaryLayer.factorDimension layer =
      _root_.ElementaryNormalSeries.ElementaryLayer.dimension layer :=
  _root_.ElementaryNormalSeries.ElementaryLayer.factorDimension_eq layer

theorem quotient_card_lt {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hN_ne : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G :=
  _root_.ElementaryNormalSeries.quotient_card_lt N hN_ne

theorem comap_bot_quotient {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    (⊥ : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N) = N :=
  _root_.ElementaryNormalSeries.comap_bot_quotient N

theorem exists_chain_of_card :
    ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n →
      ∃ d q : ℕ,
        Nonempty (_root_.ElementaryNormalSeries.Chain
          (⊥ : Subgroup G) (⊤ : Subgroup G) d q) :=
  _root_.ElementaryNormalSeries.exists_chain_of_card

theorem exists_elementary_chain {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] :
    ∃ d : ℕ,
      Nonempty (_root_.ElementaryNormalSeries.Chain
        (⊥ : Subgroup G) (⊤ : Subgroup G) d (Nat.card G)) ∧
      2 ^ d ≤ Nat.card G :=
  _root_.ElementaryNormalSeries.exists_elementary_chain (G := G)

theorem dimension_le_of_two_pow_le (d b : ℕ) (hpow : 2 ^ d ≤ 2 ^ b) : d ≤ b :=
  _root_.ElementaryNormalSeries.dimension_le_of_two_pow_le d b hpow

theorem exists_chain_of_dyadic_order {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] (b : ℕ) (hcard : Nat.card G ≤ 2 ^ b) :
    ∃ d : ℕ, d ≤ b ∧
      Nonempty (_root_.ElementaryNormalSeries.Chain
        (⊥ : Subgroup G) (⊤ : Subgroup G) d (Nat.card G)) :=
  _root_.ElementaryNormalSeries.exists_chain_of_dyadic_order b hcard

theorem exists_chain_of_affine_order_budget {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] (m : ℕ)
    (hcard : Nat.card G ≤ 2 ^ (m * (m + 1))) :
    ∃ d : ℕ, d ≤ m * (m + 1) ∧
      Nonempty (_root_.ElementaryNormalSeries.Chain
        (⊥ : Subgroup G) (⊤ : Subgroup G) d (Nat.card G)) :=
  _root_.ElementaryNormalSeries.exists_chain_of_affine_order_budget m hcard

end OMA.Research.ElementaryNormalSeries.TheoremGuards
