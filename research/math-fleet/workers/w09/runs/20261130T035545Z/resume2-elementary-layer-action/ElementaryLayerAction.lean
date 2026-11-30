import Mathlib

/-! Exact theorem-body excerpts from reviewed same-repository inputs. -/

namespace LargeOrbitTransport

universe u v
variable {G : Type u} [Group G] {B : Type v} [Group B]

theorem normal_comap_explicit (π : G →* B) (N : Subgroup B) (hN : N.Normal) :
    (N.comap π).Normal := {
  conj_mem := fun n hn g => by
    change π (g * n * g⁻¹) ∈ N
    simpa only [map_mul, map_inv] using hN.conj_mem (π n) hn (π g)
}

theorem comap_top_eq_top (π : G →* B) :
    (⊤ : Subgroup B).comap π = ⊤ := by
  apply le_antisymm le_top
  intro g hg
  trivial

end LargeOrbitTransport

namespace PrimitiveSolubleAction

open scoped Classical commutatorElement

theorem exists_normal_elem_abelian {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : Nontrivial G) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup G),
      N.Normal ∧ N ≠ ⊥ ∧ (∀ x y : N, x * y = y * x) ∧ (∀ x : N, x ^ p = 1) := by
  have hex : ∃ m, derivedSeries G m = ⊥ := Group.IsSolvable.solvable
  let m := Nat.find hex
  have hm : derivedSeries G m = ⊥ := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, derivedSeries_zero] at hm
    obtain ⟨x, y, hxy⟩ := hG
    have hx : x = 1 := (Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top x))
    have hy : y = 1 := (Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top y))
    exact hxy (hx.trans hy.symm)
  let k := m - 1
  have hkm : k + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
  let A : Subgroup G := derivedSeries G k
  have hA_ne : A ≠ ⊥ := Nat.find_min hex (show k < m by omega)
  have hA_norm : A.Normal := derivedSeries_normal G k
  have hA_comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    intro x hx y hy
    have hcomm : ⁅x, y⁆ ∈ derivedSeries G (k + 1) := by
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hx hy
    rw [hkm, hm, Subgroup.mem_bot] at hcomm
    rw [commutatorElement_def] at hcomm
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hcomm]
      _ = y * x := one_mul _
  have hA_nontriv : Nontrivial A := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    exact hA_ne
  let _ : Fintype A := Fintype.ofFinite A
  have hcardA : 1 < Fintype.card A := Fintype.one_lt_card
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hcardA)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card (G := A) p hpdvd
  let N : Subgroup G := {
    carrier := {g : G | g ∈ A ∧ g ^ p = 1}
    one_mem' := ⟨A.one_mem, one_pow p⟩
    mul_mem' := fun {x y} hx hy => by
      refine ⟨A.mul_mem hx.1 hy.1, ?_⟩
      rw [(show Commute x y from hA_comm x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]
    inv_mem' := fun {x} hx => ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩
  }
  have hN_norm : N.Normal := {
    conj_mem := fun n hn g => by
      refine ⟨hA_norm.conj_mem n hn.1 g, ?_⟩
      rw [conj_pow, hn.2, mul_one, mul_inv_cancel]
  }
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have haN : (a : G) ∈ N := by
      refine ⟨a.2, ?_⟩
      have h1 : a ^ p = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
      have h2 := congrArg Subtype.val h1
      simpa using h2
    rw [hbot, Subgroup.mem_bot] at haN
    have ha1 : a = 1 := Subtype.ext haN
    rw [ha1, orderOf_one] at ha_ord
    exact hp.ne_one ha_ord.symm
  refine ⟨p, ⟨hp⟩, N, hN_norm, hN_ne, ?_, ?_⟩
  · intro x y
    exact Subtype.ext (hA_comm x.1 x.2.1 y.1 y.2.1)
  · intro x
    exact Subtype.ext x.2.2

end PrimitiveSolubleAction


/-!
Actual elementary normal-factor series and their dimension/order budget.

Uncompiled source candidate. It constructs the normal series; no induced-module
generator saving or large-orbit tuple bound is assumed or concluded.
-/

namespace ElementaryNormalSeries

universe u v
variable {G : Type u} [Group G] {B : Type v} [Group B]

theorem normal_bot_explicit : (⊥ : Subgroup G).Normal := {
  conj_mem := fun n hn g => by
    change n = 1 at hn
    change g * n * g⁻¹ = 1
    rw [hn, mul_one, mul_inv_cancel]
}

theorem card_bot : Nat.card (⊥ : Subgroup G) = 1 := by
  let e : (⊥ : Subgroup G) ≃ PUnit := {
    toFun := fun _ => PUnit.unit
    invFun := fun _ => 1
    left_inv := fun x => by
      apply Subtype.ext
      exact (show (x : G) = 1 from x.property).symm
    right_inv := fun x => by cases x; rfl
  }
  simpa using Nat.card_congr e

theorem card_top : Nat.card (⊤ : Subgroup G) = Nat.card G := by
  let e : (⊤ : Subgroup G) ≃ G := {
    toFun := Subtype.val
    invFun := fun g => ⟨g, by trivial⟩
    left_inv := fun g => rfl
    right_inv := fun g => rfl
  }
  exact Nat.card_congr e

theorem card_pos [Finite G] : 0 < Nat.card G := by
  letI : Fintype G := Fintype.ofFinite G
  simpa only [Nat.card_eq_fintype_card] using
    (Fintype.card_pos_iff.mpr ⟨(1 : G)⟩ : 0 < Fintype.card G)

/-- The actual range has the same cardinal as the codomain under surjectivity. -/
theorem card_range_of_surjective (π : G →* B) (hπ : Function.Surjective π) :
    Nat.card π.range = Nat.card B := by
  have hval : Function.Bijective (fun z : π.range => (z : B)) := by
    refine ⟨Subtype.val_injective, ?_⟩
    intro b
    obtain ⟨g, hg⟩ := hπ b
    exact ⟨⟨b, ⟨g, hg⟩⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective _ hval)

/-- The quotient/kernel cardinal formula, with the actual codomain justified. -/
theorem card_eq_target_mul_kernel (π : G →* B) (hπ : Function.Surjective π) :
    Nat.card G = Nat.card B * Nat.card π.ker := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
  have hq : Nat.card (G ⧸ π.ker) = Nat.card π.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv
  rw [hq, card_range_of_surjective π hπ] at h
  exact h

/-- Restriction of the actual homomorphism to the inverse image of K. -/
def comapProjection (π : G →* B) (K : Subgroup B) : K.comap π →* K := {
  toFun := fun x => ⟨π (x : G), x.property⟩
  map_one' := by apply Subtype.ext; exact π.map_one
  map_mul' := fun x y => by apply Subtype.ext; exact π.map_mul x y
}

theorem comapProjection_surjective (π : G →* B) (hπ : Function.Surjective π)
    (K : Subgroup B) : Function.Surjective (comapProjection π K) := by
  intro b
  obtain ⟨g, hg⟩ := hπ (b : B)
  have hgK : g ∈ K.comap π := by
    change π g ∈ K
    rw [hg]
    exact b.property
  refine ⟨⟨g, hgK⟩, ?_⟩
  apply Subtype.ext
  exact hg

/-- The kernel of the restricted projection is exactly the original kernel
with one extra subtype wrapper. This explicit equivalence removes it. -/
def comapProjectionKernelEquiv (π : G →* B) (K : Subgroup B) :
    (comapProjection π K).ker ≃ π.ker := {
  toFun := fun x => ⟨x.1.1, by
    have h : comapProjection π K x.1 = 1 := x.property
    exact congrArg (fun z : K => (z : B)) h⟩
  invFun := fun x =>
    let g : K.comap π := ⟨x.1, by
      change π x.1 ∈ K
      rw [show π x.1 = 1 from x.property]
      exact K.one_mem⟩
    ⟨g, by
      change comapProjection π K g = 1
      apply Subtype.ext
      exact x.property⟩
  left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv := fun x => by apply Subtype.ext; rfl
}

theorem card_comap_of_surjective (π : G →* B) (hπ : Function.Surjective π)
    (K : Subgroup B) :
    Nat.card (K.comap π) = Nat.card K * Nat.card π.ker := by
  have h := card_eq_target_mul_kernel (comapProjection π K)
    (comapProjection_surjective π hπ K)
  rw [Nat.card_congr (comapProjectionKernelEquiv π K)] at h
  exact h

def commGroupOfCommuting (hcomm : ∀ a b : G, a * b = b * a) : CommGroup G := {
  (inferInstance : Group G) with
  mul_comm := hcomm
}

section PrimeModule

variable {V : Type*} [AddCommGroup V]

/-- The same explicit prime-field scalar construction as the reviewed H3 body. -/
def primeTorsionModule (p : ℕ) [Fact p.Prime] (hV : ∀ x : V, p • x = 0) :
    Module (ZMod p) V where
  smul c x := c.val • x
  one_smul x := by
    have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    change (1 : ZMod p).val • x = x
    rw [h1, one_nsmul]
  mul_smul c₁ c₂ x := by
    change (c₁ * c₂).val • x = c₁.val • (c₂.val • x)
    rw [ZMod.val_mul, ← mul_nsmul, mul_comm c₂.val c₁.val]
    have hmod : c₁.val * c₂.val =
        p * (c₁.val * c₂.val / p) + (c₁.val * c₂.val % p) :=
      (Nat.div_add_mod _ _).symm
    conv_rhs => rw [hmod, add_nsmul, mul_comm p, mul_nsmul, hV, zero_add]
  smul_zero c := smul_zero c.val
  smul_add c x y := smul_add c.val x y
  add_smul c₁ c₂ x := by
    change (c₁ + c₂).val • x = c₁.val • x + c₂.val • x
    rw [ZMod.val_add, ← add_nsmul]
    have hmod : c₁.val + c₂.val =
        p * ((c₁.val + c₂.val) / p) + ((c₁.val + c₂.val) % p) :=
      (Nat.div_add_mod _ _).symm
    conv_rhs => rw [hmod, add_nsmul, mul_comm p, mul_nsmul, hV, zero_add]
  zero_smul x := by
    change (0 : ZMod p).val • x = 0
    rw [ZMod.val_zero, zero_nsmul]

end PrimeModule

noncomputable def primeDimension (p : ℕ) [Fact p.Prime]
    (hcomm : ∀ a b : G, a * b = b * a) (hpow : ∀ a : G, a ^ p = 1) : ℕ :=
  letI : CommGroup G := commGroupOfCommuting hcomm
  letI : Module (ZMod p) (Additive G) :=
    primeTorsionModule p (fun a : Additive G => hpow (Additive.toMul a))
  Module.finrank (ZMod p) (Additive G)

theorem card_eq_pow_primeDimension [Finite G] (p : ℕ) [Fact p.Prime]
    (hcomm : ∀ a b : G, a * b = b * a) (hpow : ∀ a : G, a ^ p = 1) :
    Nat.card G = p ^ primeDimension p hcomm hpow := by
  letI : CommGroup G := commGroupOfCommuting hcomm
  letI : Module (ZMod p) (Additive G) :=
    primeTorsionModule p (fun a : Additive G => hpow (Additive.toMul a))
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (Additive G) := Fintype.ofFinite (Additive G)
  change Nat.card G = p ^ Module.finrank (ZMod p) (Additive G)
  have h : Fintype.card (Additive G) =
      (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) (Additive G) :=
    Module.card_eq_pow_finrank
  rw [ZMod.card] at h
  rw [Nat.card_congr Additive.toMul.symm, Nat.card_eq_fintype_card, h]

/-- An actual elementary normal section, with its prime-power order.
The commutator and power fields are membership statements in the lower term. -/
structure ElementaryLayer (L K : Subgroup G) where
  lower_normal : L.Normal
  upper_normal : K.Normal
  lower_le_upper : L ≤ K
  prime : ℕ
  prime_is_prime : prime.Prime
  dimension : ℕ
  dimension_pos : 1 ≤ dimension
  commutator_mem : ∀ a : G, a ∈ K → ∀ b : G, b ∈ K →
    a * b * a⁻¹ * b⁻¹ ∈ L
  power_mem : ∀ a : G, a ∈ K → a ^ prime ∈ L
  card_eq : Nat.card K = Nat.card L * prime ^ dimension

/-- Pullback proves normality, commutator membership, powers and exact
factor order; no new factor-order hypothesis is introduced. -/
def pullbackLayer (π : G →* B) (hπ : Function.Surjective π)
    {L K : Subgroup B} (layer : ElementaryLayer L K) :
    ElementaryLayer (L.comap π) (K.comap π) := {
  lower_normal := LargeOrbitTransport.normal_comap_explicit π L layer.lower_normal
  upper_normal := LargeOrbitTransport.normal_comap_explicit π K layer.upper_normal
  lower_le_upper := fun g hg => layer.lower_le_upper hg
  prime := layer.prime
  prime_is_prime := layer.prime_is_prime
  dimension := layer.dimension
  dimension_pos := layer.dimension_pos
  commutator_mem := by
    intro a ha b hb
    change π (a * b * a⁻¹ * b⁻¹) ∈ L
    simpa only [map_mul, map_inv] using layer.commutator_mem (π a) ha (π b) hb
  power_mem := by
    intro a ha
    change π (a ^ layer.prime) ∈ L
    simpa only [map_pow] using layer.power_mem (π a) ha
  card_eq := by
    rw [card_comap_of_surjective π hπ K, card_comap_of_surjective π hπ L,
      layer.card_eq]
    ring
}

/-- A finite G-normal chain carrying the sum of dimensions and product of
the actual prime-power section orders. -/
inductive Chain : Subgroup G → Subgroup G → ℕ → ℕ → Type u
  | refl (N : Subgroup G) (hN : N.Normal) : Chain N N 0 1
  | step {L M K : Subgroup G} {d q : ℕ}
      (layer : ElementaryLayer M K) (tail : Chain L M d q) :
      Chain L K (layer.dimension + d) (layer.prime ^ layer.dimension * q)

def Chain.concat {L M K : Subgroup G} {a b r s : ℕ}
    (lower : Chain L M a r) (upper : Chain M K b s) :
    Chain L K (b + a) (s * r) := by
  induction upper with
  | refl N hN =>
      simpa only [Nat.zero_add, Nat.one_mul] using lower
  | step layer tail ih =>
      simpa only [Nat.add_assoc, Nat.mul_assoc] using Chain.step layer ih

def Chain.pullback (π : G →* B) (hπ : Function.Surjective π)
    {L K : Subgroup B} {d q : ℕ} (chain : Chain L K d q) :
    Chain (L.comap π) (K.comap π) d q := by
  induction chain with
  | refl N hN =>
      exact Chain.refl _ (LargeOrbitTransport.normal_comap_explicit π N hN)
  | step layer tail ih =>
      exact Chain.step (pullbackLayer π hπ layer) ih

theorem Chain.card_eq {L K : Subgroup G} {d q : ℕ} (chain : Chain L K d q) :
    Nat.card K = Nat.card L * q := by
  induction chain with
  | refl N hN => simp
  | step layer tail ih =>
      rw [layer.card_eq, ih]
      ring

theorem Chain.two_pow_dimension_le {L K : Subgroup G} {d q : ℕ}
    (chain : Chain L K d q) : 2 ^ d ≤ q := by
  induction chain with
  | refl N hN => simp
  | step layer tail ih =>
      rw [pow_add]
      exact Nat.mul_le_mul
        (Nat.pow_le_pow_left layer.prime_is_prime.two_le layer.dimension) ih

theorem Chain.lower_normal {L K : Subgroup G} {d q : ℕ}
    (chain : Chain L K d q) : L.Normal := by
  induction chain with
  | refl N hN => exact hN
  | step layer tail ih => exact ih

theorem Chain.upper_normal {L K : Subgroup G} {d q : ℕ}
    (chain : Chain L K d q) : K.Normal := by
  cases chain with
  | refl N hN => exact hN
  | step layer tail => exact layer.upper_normal

theorem Chain.lower_le_upper {L K : Subgroup G} {d q : ℕ}
    (chain : Chain L K d q) : L ≤ K := by
  induction chain with
  | refl N hN => exact le_rfl
  | step layer tail ih => exact ih.trans layer.lower_le_upper

end ElementaryNormalSeries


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


/-!
The actual ambient conjugation representation on a stored elementary normal
factor. All normality and linearity facts are proved from the layer data.
This extension is an uncompiled source candidate, not a generator estimate.
-/

namespace ElementaryLayerAction

open ElementaryNormalSeries

universe u
variable {G : Type u} [Group G] {L K : Subgroup G}

/-- Ambient conjugation restricts to K using its stored G-normality. -/
def upperConjugation (layer : ElementaryLayer L K) (g : G) : K →* K where
  toFun x := ⟨g * (x : G) * g⁻¹, layer.upper_normal.conj_mem x x.property g⟩
  map_one' := by
    apply Subtype.ext
    change g * 1 * g⁻¹ = 1
    group
  map_mul' x y := by
    apply Subtype.ext
    change g * ((x : G) * (y : G)) * g⁻¹ =
      (g * (x : G) * g⁻¹) * (g * (y : G) * g⁻¹)
    group

theorem upperConjugation_one (layer : ElementaryLayer L K) (x : K) :
    upperConjugation layer 1 x = x := by
  apply Subtype.ext
  change (1 : G) * (x : G) * 1⁻¹ = (x : G)
  group

theorem upperConjugation_mul (layer : ElementaryLayer L K) (g h : G) (x : K) :
    upperConjugation layer (g * h) x =
      upperConjugation layer g (upperConjugation layer h x) := by
  apply Subtype.ext
  change (g * h) * (x : G) * (g * h)⁻¹ =
    g * (h * (x : G) * h⁻¹) * g⁻¹
  group

/-- The same ambient conjugation preserves the lower subgroup inside K. -/
theorem upperConjugation_preserves_lower (layer : ElementaryLayer L K) (g : G) :
    L.comap K.subtype ≤ (L.comap K.subtype).comap (upperConjugation layer g) := by
  intro x hx
  change g * (x : G) * g⁻¹ ∈ L
  exact layer.lower_normal.conj_mem (x : G) hx g

/-- The actual quotient homomorphism descends because lower preservation was proved. -/
def quotientConjugation (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    (K ⧸ L.comap K.subtype) →* (K ⧸ L.comap K.subtype) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  exact QuotientGroup.map (L.comap K.subtype) (L.comap K.subtype)
    (upperConjugation layer g) (upperConjugation_preserves_lower layer g)

theorem quotientConjugation_mk (layer : ElementaryLayer L K) (g : G) (x : K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    quotientConjugation layer g ((QuotientGroup.mk' (L.comap K.subtype)) x) =
      (QuotientGroup.mk' (L.comap K.subtype)) (upperConjugation layer g x) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  exact QuotientGroup.map_mk' (L.comap K.subtype) (L.comap K.subtype)
    (upperConjugation layer g) (upperConjugation_preserves_lower layer g) x

theorem quotientConjugation_one (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ z : K ⧸ L.comap K.subtype, quotientConjugation layer 1 z = z := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (L.comap K.subtype) z
  rw [quotientConjugation_mk layer 1 x, upperConjugation_one layer x]

theorem quotientConjugation_mul (layer : ElementaryLayer L K) (g h : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ z : K ⧸ L.comap K.subtype,
      quotientConjugation layer (g * h) z =
        quotientConjugation layer g (quotientConjugation layer h z) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (L.comap K.subtype) z
  rw [quotientConjugation_mk layer (g * h) x,
    quotientConjugation_mk layer h x,
    quotientConjugation_mk layer g (upperConjugation layer h x),
    upperConjugation_mul layer g h x]

theorem quotientConjugation_inv_left (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ z : K ⧸ L.comap K.subtype,
      quotientConjugation layer g⁻¹ (quotientConjugation layer g z) = z := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro z
  rw [← quotientConjugation_mul layer g⁻¹ g z, inv_mul_cancel,
    quotientConjugation_one layer z]

theorem quotientConjugation_inv_right (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ z : K ⧸ L.comap K.subtype,
      quotientConjugation layer g (quotientConjugation layer g⁻¹ z) = z := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro z
  rw [← quotientConjugation_mul layer g g⁻¹ z, mul_inv_cancel,
    quotientConjugation_one layer z]

/-- Inverse ambient conjugation supplies the inverse on the actual quotient. -/
def quotientConjugationEquiv (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    (K ⧸ L.comap K.subtype) ≃* (K ⧸ L.comap K.subtype) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  exact {
    toFun := quotientConjugation layer g
    invFun := quotientConjugation layer g⁻¹
    left_inv := quotientConjugation_inv_left layer g
    right_inv := quotientConjugation_inv_right layer g
    map_mul' := (quotientConjugation layer g).map_mul
  }

def quotientConjugationHom (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    G →* ((K ⧸ L.comap K.subtype) ≃* (K ⧸ L.comap K.subtype)) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  exact {
    toFun := quotientConjugationEquiv layer
    map_one' := by
      ext z
      exact quotientConjugation_one layer z
    map_mul' := by
      intro g h
      ext z
      exact quotientConjugation_mul layer g h z
  }

/-- Inner conjugation by K is trivial on the abelian factor K/L. -/
theorem quotientConjugation_of_mem_upper (layer : ElementaryLayer L K)
    (g : G) (hg : g ∈ K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ z : K ⧸ L.comap K.subtype, quotientConjugation layer g z = z := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (L.comap K.subtype) z
  let k : K := ⟨g, hg⟩
  let π := QuotientGroup.mk' (L.comap K.subtype)
  have hupper : upperConjugation layer g x = k * x * k⁻¹ := by
    apply Subtype.ext
    rfl
  calc
    quotientConjugation layer g (π x) = π (upperConjugation layer g x) :=
      quotientConjugation_mk layer g x
    _ = π (k * x * k⁻¹) := congrArg π hupper
    _ = π k * π x * (π k)⁻¹ := by rw [map_mul, map_mul, map_inv]
    _ = π x := by
      rw [layer.factor_commutative (π k) (π x), mul_assoc, mul_inv_cancel, mul_one]

/-- The canonical commutative structure used in the frozen dimension theorem. -/
def factorCommGroup (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    CommGroup (K ⧸ L.comap K.subtype) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  exact commGroupOfCommuting layer.factor_commutative

/-- Exactly the canonical prime-field scalar structure from the series package. -/
def factorModule (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  exact primeTorsionModule layer.prime
    (fun a : Additive (K ⧸ L.comap K.subtype) =>
      layer.factor_power (Additive.toMul a))

/-- The quotient conjugation equivalence written on the additive factor. -/
def additiveConjugation (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    Additive (K ⧸ L.comap K.subtype) ≃+ Additive (K ⧸ L.comap K.subtype) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  exact {
    toFun := fun x => Additive.toMul.symm
      (quotientConjugation layer g (Additive.toMul x))
    invFun := fun x => Additive.toMul.symm
      (quotientConjugation layer g⁻¹ (Additive.toMul x))
    left_inv := by
      intro x
      apply Additive.toMul.injective
      change quotientConjugation layer g⁻¹
        (quotientConjugation layer g (Additive.toMul x)) = Additive.toMul x
      exact quotientConjugation_inv_left layer g (Additive.toMul x)
    right_inv := by
      intro x
      apply Additive.toMul.injective
      change quotientConjugation layer g
        (quotientConjugation layer g⁻¹ (Additive.toMul x)) = Additive.toMul x
      exact quotientConjugation_inv_right layer g (Additive.toMul x)
    map_add' := by
      intro x y
      apply Additive.toMul.injective
      change quotientConjugation layer g (Additive.toMul x * Additive.toMul y) =
        quotientConjugation layer g (Additive.toMul x) *
          quotientConjugation layer g (Additive.toMul y)
      exact (quotientConjugation layer g).map_mul _ _
  }

/-- Canonical scalars are repeated addition, so actual conjugation is linear. -/
def linearConjugation (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    Additive (K ⧸ L.comap K.subtype) ≃ₗ[ZMod layer.prime]
      Additive (K ⧸ L.comap K.subtype) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  let f := additiveConjugation layer g
  exact {
    toFun := f
    invFun := f.symm
    left_inv := f.symm_apply_apply
    right_inv := f.apply_symm_apply
    map_add' := f.map_add
    map_smul' := by
      intro c x
      change f (c.val • x) = c.val • f x
      exact f.map_nsmul c.val x
  }

/-- The requested ambient representation; product order follows actual conjugation. -/
def linearConjugationHom (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    G →* (Additive (K ⧸ L.comap K.subtype) ≃ₗ[ZMod layer.prime]
      Additive (K ⧸ L.comap K.subtype)) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  exact {
    toFun := linearConjugation layer
    map_one' := by
      ext x
      apply Additive.toMul.injective
      change quotientConjugation layer 1 (Additive.toMul x) = Additive.toMul x
      exact quotientConjugation_one layer (Additive.toMul x)
    map_mul' := by
      intro g h
      ext x
      apply Additive.toMul.injective
      change quotientConjugation layer (g * h) (Additive.toMul x) =
        quotientConjugation layer g (quotientConjugation layer h (Additive.toMul x))
      exact quotientConjugation_mul layer g h (Additive.toMul x)
  }

theorem linearConjugationHom_toMul (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    ∀ x : Additive (K ⧸ L.comap K.subtype),
      Additive.toMul (linearConjugationHom layer g x) =
        quotientConjugation layer g (Additive.toMul x) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  intro x
  rfl

/-- On an actual quotient representative, the representation is ambient conjugation. -/
theorem linearConjugationHom_mk (layer : ElementaryLayer L K) (g : G) (x : K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    Additive.toMul (linearConjugationHom layer g
      (Additive.toMul.symm ((QuotientGroup.mk' (L.comap K.subtype)) x))) =
      (QuotientGroup.mk' (L.comap K.subtype)) (upperConjugation layer g x) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  change quotientConjugation layer g ((QuotientGroup.mk' (L.comap K.subtype)) x) = _
  exact quotientConjugation_mk layer g x

theorem upper_le_linearConjugation_ker (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    K ≤ (linearConjugationHom layer).ker := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  intro g hg
  change linearConjugationHom layer g = 1
  ext x
  apply Additive.toMul.injective
  change quotientConjugation layer g (Additive.toMul x) = Additive.toMul x
  exact quotientConjugation_of_mem_upper layer g hg (Additive.toMul x)

/-- The canonical representation retains precisely the stored factor dimension. -/
theorem finrank_eq_dimension [Finite G] (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    Module.finrank (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) =
      layer.dimension := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  change layer.factorDimension = layer.dimension
  exact layer.factorDimension_eq

theorem linearConjugation_range_soluble [Group.IsSolvable G]
    (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    Group.IsSolvable (linearConjugationHom layer).range := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  exact Group.isSolvable_of_surjective (linearConjugationHom layer).rangeRestrict_surjective

end ElementaryLayerAction
