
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
