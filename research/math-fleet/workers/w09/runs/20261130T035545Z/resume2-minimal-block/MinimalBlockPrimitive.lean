import Mathlib


/-!
Public structural inputs extracted from the same-repository primitive soluble
permutation proof.  This candidate has not been compiled or kernel-checked.
The complete normal elementary-abelian construction is retained from the pinned
H3 source, with its private visibility removed and its namespace changed.
-/

namespace PrimitiveSolubleAction

open scoped Classical commutatorElement

variable {α : Type*}

/-- Transitivity of a concrete permutation subgroup. -/
def IsTransitive (D : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ x y : α, ∃ g : D, (g : Equiv.Perm α) x = y

/--
A primitive action is transitive and has no proper invariant equivalence relation
containing two distinct related points.  Faithfulness is built into the concrete
subgroup of permutations rather than supplied as an additional abstract action.
-/
def IsPrimitive (D : Subgroup (Equiv.Perm α)) : Prop :=
  IsTransitive D ∧
    ∀ s : Setoid α,
      (∀ (g : D) (x y : α), s.r x y →
        s.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y)) →
      (∃ x y : α, x ≠ y ∧ s.r x y) →
      ∀ u v : α, s.r u v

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

/-- A transitive action on a nontrivial set has a nontrivial permutation group. -/
theorem nontrivial_of_transitive [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) (htrans : IsTransitive D) : Nontrivial D := by
  obtain ⟨x, y, hxy⟩ := (inferInstance : Nontrivial α)
  obtain ⟨g, hg⟩ := htrans x y
  refine ⟨⟨g, 1, ?_⟩⟩
  intro h1
  rw [h1] at hg
  exact hxy hg

/-- Every nontrivial normal subgroup of a primitive permutation group is transitive. -/
theorem normal_subgroup_transitive
    (D : Subgroup (Equiv.Perm α)) (hprim : IsPrimitive D)
    (N : Subgroup D) (hN : N.Normal) (hN_ne : N ≠ ⊥) :
    ∀ x y : α, ∃ g : N, ((g : D) : Equiv.Perm α) x = y := by
  let sN : Setoid α := {
    r := fun x y => ∃ g : N, ((g : D) : Equiv.Perm α) x = y
    iseqv := {
      refl := fun x => ⟨1, rfl⟩
      symm := fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, by
        rw [← hg]
        change (((g⁻¹ * g : N) : D) : Equiv.Perm α) x = x
        simp⟩
      trans := fun {x y z} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by
        change ((g₂ : D) : Equiv.Perm α) (((g₁ : D) : Equiv.Perm α) x) = z
        rw [h₁, h₂]⟩
    }
  }
  have hsN_inv : ∀ (g : D) (x y : α), sN.r x y →
      sN.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y) := by
    intro g x y ⟨a, ha⟩
    refine ⟨⟨g * a.1 * g⁻¹, hN.conj_mem a.1 a.2 g⟩, ?_⟩
    change ((g : Equiv.Perm α) (((a : D) : Equiv.Perm α)
      (((g⁻¹ : D) : Equiv.Perm α) ((g : Equiv.Perm α) x)))) =
        (g : Equiv.Perm α) y
    have hcancel : (((g⁻¹ : D) : Equiv.Perm α) ((g : Equiv.Perm α) x)) = x := by
      change ((g⁻¹ * g : D) : Equiv.Perm α) x = x
      simp
    rw [hcancel, ha]
  have hsN_nondiag : ∃ x y : α, x ≠ y ∧ sN.r x y := by
    have hexN : ∃ g : N, g ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hN_ne
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      exact congrArg Subtype.val (hall ⟨g, hg⟩)
    obtain ⟨g, hgne⟩ := hexN
    have hperm_ne : ((g : D) : Equiv.Perm α) ≠ 1 := by
      intro h1
      exact hgne (Subtype.ext (Subtype.ext h1))
    have hex_x : ∃ x : α, ((g : D) : Equiv.Perm α) x ≠ x := by
      by_contra hall
      push Not at hall
      apply hperm_ne
      ext x
      exact hall x
    obtain ⟨x, hx⟩ := hex_x
    exact ⟨x, ((g : D) : Equiv.Perm α) x, hx.symm, g, rfl⟩
  exact hprim.2 sN hsN_inv hsN_nondiag

/-- A finite nontrivial primitive soluble permutation group has a transitive elementary abelian normal subgroup. -/
theorem exists_normal_elem_abelian_transitive [Fintype α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D] (hprim : IsPrimitive D) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup D),
      N.Normal ∧ N ≠ ⊥ ∧ (∀ a b : N, a * b = b * a) ∧
      (∀ a : N, a ^ p = 1) ∧
      (∀ x y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x = y) := by
  obtain ⟨p, hp, N, hN, hN_ne, hcomm, hpow⟩ :=
    exists_normal_elem_abelian (G := D) (nontrivial_of_transitive D hprim.1)
  exact ⟨p, hp, N, hN, hN_ne, hcomm, hpow,
    normal_subgroup_transitive D hprim N hN hN_ne⟩

end PrimitiveSolubleAction


/-!
Uniform block-system coordinates for a concrete transitive permutation group.
The quotient and one base-fiber stabilizer image are constructed explicitly.
This is an uncompiled source candidate; see DEVELOPMENT.md for exact scope.
-/

namespace BlockSystemCoordinates

variable {α : Type*}
variable (D : Subgroup (Equiv.Perm α)) (s : Setoid α)
variable (hInv : ∀ (g : D) (x y : α),
  s.r x y → s.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y))

/-- The quotient block containing a point. -/
def block (x : α) : Quotient s := Quotient.mk s x

/-- A fiber of the quotient projection. -/
def Fiber (b : Quotient s) := {x : α // block s x = b}

/-- Invariance of the equivalence relation gives an actual quotient permutation. -/
def blockAction (g : D) : Equiv.Perm (Quotient s) := by
  letI : Setoid α := s
  exact {
    toFun := Quotient.map' (g : Equiv.Perm α) (hInv g)
    invFun := Quotient.map' ((g⁻¹ : D) : Equiv.Perm α) (hInv g⁻¹)
    left_inv := fun b => Quotient.inductionOn' b fun x => by
      change Quotient.mk s (((g⁻¹ : D) : Equiv.Perm α) ((g : Equiv.Perm α) x)) =
        Quotient.mk s x
      have hx : ((g⁻¹ : D) : Equiv.Perm α) ((g : Equiv.Perm α) x) = x := by
        change ((g⁻¹ * g : D) : Equiv.Perm α) x = x
        simp
      rw [hx]
    right_inv := fun b => Quotient.inductionOn' b fun x => by
      change Quotient.mk s ((g : Equiv.Perm α) (((g⁻¹ : D) : Equiv.Perm α) x)) =
        Quotient.mk s x
      have hx : (g : Equiv.Perm α) (((g⁻¹ : D) : Equiv.Perm α) x) = x := by
        change ((g * g⁻¹ : D) : Equiv.Perm α) x = x
        simp
      rw [hx]
  }

def blockHom : D →* Equiv.Perm (Quotient s) where
  toFun := blockAction D s hInv
  map_one' := by
    apply Equiv.ext
    intro b
    exact Quotient.inductionOn' b fun x => rfl
  map_mul' g h := by
    apply Equiv.ext
    intro b
    exact Quotient.inductionOn' b fun x => rfl

theorem blockHom_apply (g : D) (x : α) :
    blockHom D s hInv g (block s x) = block s ((g : Equiv.Perm α) x) := rfl

/-- The top permutation group is the actual quotient-action image. -/
def quotientImage : Subgroup (Equiv.Perm (Quotient s)) := (blockHom D s hInv).range

variable (x₀ : α)

/-- The setwise stabilizer of the base quotient fiber, as a subgroup of D. -/
def baseStabilizer : Subgroup D where
  carrier := {g | blockHom D s hInv g (block s x₀) = block s x₀}
  one_mem' := by
    rw [map_one]
    rfl
  mul_mem' := by
    intro g h hg hh
    rw [map_mul]
    change blockHom D s hInv g (blockHom D s hInv h (block s x₀)) = block s x₀
    rw [hh, hg]
  inv_mem' := by
    intro g hg
    rw [map_inv]
    change (blockHom D s hInv g).symm (block s x₀) = block s x₀
    have hi := congrArg (fun b => (blockHom D s hInv g).symm b) hg
    simpa only [Equiv.symm_apply_apply] using hi.symm

/-- Restrict a base-block stabilizer element to the actual base fiber. -/
def fiberAction (g : baseStabilizer D s hInv x₀) :
    Equiv.Perm (Fiber s (block s x₀)) where
  toFun x := ⟨((g : D) : Equiv.Perm α) x.1, by
    change blockHom D s hInv (g : D) (block s x.1) = block s x₀
    rw [x.2]
    exact g.2⟩
  invFun x := ⟨(((g⁻¹ : baseStabilizer D s hInv x₀) : D) : Equiv.Perm α) x.1, by
    change blockHom D s hInv ((g⁻¹ : baseStabilizer D s hInv x₀) : D)
      (block s x.1) = block s x₀
    rw [x.2]
    exact (g⁻¹).2⟩
  left_inv x := by
    apply Subtype.ext
    change (((g⁻¹ * g : baseStabilizer D s hInv x₀) : D) : Equiv.Perm α) x.1 = x.1
    simp
  right_inv x := by
    apply Subtype.ext
    change (((g * g⁻¹ : baseStabilizer D s hInv x₀) : D) : Equiv.Perm α) x.1 = x.1
    simp

def fiberHom : baseStabilizer D s hInv x₀ →*
    Equiv.Perm (Fiber s (block s x₀)) where
  toFun := fiberAction D s hInv x₀
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl
  map_mul' g h := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl

/-- The same local factor is used for every quotient block. -/
def baseImage : Subgroup (Equiv.Perm (Fiber s (block s x₀))) :=
  (fiberHom D s hInv x₀).range

theorem baseFiber_nonempty : Nonempty (Fiber s (block s x₀)) := ⟨⟨x₀, rfl⟩⟩

variable (htrans : ∀ x y : α, ∃ g : D, (g : Equiv.Perm α) x = y)

theorem quotient_action_transitive : ∀ b c : Quotient s,
    ∃ g : D, blockHom D s hInv g b = c := by
  intro b c
  refine Quotient.inductionOn' b fun x => ?_
  refine Quotient.inductionOn' c fun y => ?_
  obtain ⟨g, hg⟩ := htrans x y
  refine ⟨g, ?_⟩
  change block s ((g : Equiv.Perm α) x) = block s y
  rw [hg]

theorem quotientImage_transitive : ∀ b c : Quotient s,
    ∃ q : quotientImage D s hInv, (q : Equiv.Perm (Quotient s)) b = c := by
  intro b c
  obtain ⟨g, hg⟩ := quotient_action_transitive D s hInv htrans b c
  exact ⟨⟨blockHom D s hInv g, ⟨g, rfl⟩⟩, hg⟩

theorem baseImage_transitive : ∀ x y : Fiber s (block s x₀),
    ∃ p : baseImage D s hInv x₀,
      (p : Equiv.Perm (Fiber s (block s x₀))) x = y := by
  intro x y
  obtain ⟨g, hg⟩ := htrans x.1 y.1
  have hstab : g ∈ baseStabilizer D s hInv x₀ := by
    change blockHom D s hInv g (block s x₀) = block s x₀
    calc
      blockHom D s hInv g (block s x₀) = blockHom D s hInv g (block s x.1) := by
        rw [x.2]
      _ = block s ((g : Equiv.Perm α) x.1) := rfl
      _ = block s y.1 := congrArg (block s) hg
      _ = block s x₀ := y.2
  let k : baseStabilizer D s hInv x₀ := ⟨g, hstab⟩
  refine ⟨⟨fiberHom D s hInv x₀ k, ⟨k, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  exact hg

/-- Choose an actual group element carrying the base block to each block. -/
noncomputable def transporter (b : Quotient s) : D :=
  Classical.choose (quotient_action_transitive D s hInv htrans (block s x₀) b)

theorem transporter_spec (b : Quotient s) :
    blockHom D s hInv (transporter D s hInv x₀ htrans b) (block s x₀) = b :=
  Classical.choose_spec (quotient_action_transitive D s hInv htrans (block s x₀) b)

theorem transporter_maps (b : Quotient s) (x : Fiber s (block s x₀)) :
    block s ((transporter D s hInv x₀ htrans b : Equiv.Perm α) x.1) = b := by
  change blockHom D s hInv (transporter D s hInv x₀ htrans b) (block s x.1) = b
  rw [x.2]
  exact transporter_spec D s hInv x₀ htrans b

theorem transporter_inverse_mem (b : Quotient s) (a : α) (ha : block s a = b) :
    block s ((transporter D s hInv x₀ htrans b : Equiv.Perm α).symm a) =
      block s x₀ := by
  apply (blockHom D s hInv (transporter D s hInv x₀ htrans b)).injective
  calc
    blockHom D s hInv (transporter D s hInv x₀ htrans b)
        (block s ((transporter D s hInv x₀ htrans b : Equiv.Perm α).symm a)) =
      block s ((transporter D s hInv x₀ htrans b : Equiv.Perm α)
        ((transporter D s hInv x₀ htrans b : Equiv.Perm α).symm a)) := rfl
    _ = block s a := by rw [Equiv.apply_symm_apply]
    _ = b := ha
    _ = blockHom D s hInv (transporter D s hInv x₀ htrans b) (block s x₀) :=
      (transporter_spec D s hInv x₀ htrans b).symm

/-- The coordinates are constructed from the actual block transporters. -/
noncomputable def coordinates : (Fiber s (block s x₀) × Quotient s) ≃ α where
  toFun z := (transporter D s hInv x₀ htrans z.2 : Equiv.Perm α) z.1.1
  invFun a :=
    (⟨(transporter D s hInv x₀ htrans (block s a) : Equiv.Perm α).symm a,
      transporter_inverse_mem D s hInv x₀ htrans (block s a) a rfl⟩,
      block s a)
  left_inv z := by
    rcases z with ⟨x, b⟩
    apply Prod.ext
    · apply Subtype.ext
      change (transporter D s hInv x₀ htrans
        (block s ((transporter D s hInv x₀ htrans b : Equiv.Perm α) x.1)) :
          Equiv.Perm α).symm
        ((transporter D s hInv x₀ htrans b : Equiv.Perm α) x.1) = x.1
      rw [transporter_maps D s hInv x₀ htrans b x]
      exact (transporter D s hInv x₀ htrans b : Equiv.Perm α).symm_apply_apply x.1
    · exact transporter_maps D s hInv x₀ htrans b x
  right_inv a := by
    change (transporter D s hInv x₀ htrans (block s a) : Equiv.Perm α)
      ((transporter D s hInv x₀ htrans (block s a) : Equiv.Perm α).symm a) = a
    exact (transporter D s hInv x₀ htrans (block s a) : Equiv.Perm α).apply_symm_apply a

theorem coordinates_apply (x : Fiber s (block s x₀)) (b : Quotient s) :
    coordinates D s hInv x₀ htrans (x, b) =
      (transporter D s hInv x₀ htrans b : Equiv.Perm α) x.1 := rfl

/-- The local component is an actual element of the same base-block stabilizer. -/
noncomputable def localStabilizer (g : D) (b : Quotient s) :
    baseStabilizer D s hInv x₀ := by
  let u : D := transporter D s hInv x₀ htrans (blockHom D s hInv g b)
  let t : D := transporter D s hInv x₀ htrans b
  refine ⟨u⁻¹ * g * t, ?_⟩
  change blockHom D s hInv (u⁻¹ * g * t) (block s x₀) = block s x₀
  rw [map_mul, map_mul, map_inv]
  change (blockHom D s hInv u).symm
    (blockHom D s hInv g (blockHom D s hInv t (block s x₀))) = block s x₀
  rw [show blockHom D s hInv t (block s x₀) = b from
    transporter_spec D s hInv x₀ htrans b]
  have hu : blockHom D s hInv u (block s x₀) = blockHom D s hInv g b :=
    transporter_spec D s hInv x₀ htrans (blockHom D s hInv g b)
  rw [← hu]
  exact (blockHom D s hInv u).symm_apply_apply (block s x₀)

theorem localStabilizer_val (g : D) (b : Quotient s) :
    (localStabilizer D s hInv x₀ htrans g b : D) =
      (transporter D s hInv x₀ htrans (blockHom D s hInv g b))⁻¹ * g *
        transporter D s hInv x₀ htrans b := rfl

theorem localStabilizer_cocycle (g : D) (b : Quotient s) :
    transporter D s hInv x₀ htrans (blockHom D s hInv g b) *
        (localStabilizer D s hInv x₀ htrans g b : D) =
      g * transporter D s hInv x₀ htrans b := by
  rw [localStabilizer_val]
  group

/-- The transporter equation is derived from the group identity, not assumed. -/
theorem transporter_equation (g : D) (b : Quotient s)
    (x : Fiber s (block s x₀)) :
    (g : Equiv.Perm α) (coordinates D s hInv x₀ htrans (x, b)) =
      coordinates D s hInv x₀ htrans
        (fiberHom D s hInv x₀ (localStabilizer D s hInv x₀ htrans g b) x,
          blockHom D s hInv g b) := by
  have h := congrArg (fun d : D => (d : Equiv.Perm α) x.1)
    (localStabilizer_cocycle D s hInv x₀ htrans g b)
  exact h.symm

/-- Every local component lies in the single base-fiber image P. -/
theorem uniform_transporter_equations (g : D) :
    ∃ q : quotientImage D s hInv, ∀ b : Quotient s,
      ∃ p : baseImage D s hInv x₀, ∀ x : Fiber s (block s x₀),
        (g : Equiv.Perm α) (coordinates D s hInv x₀ htrans (x, b)) =
          coordinates D s hInv x₀ htrans
            ((p : Equiv.Perm (Fiber s (block s x₀))) x,
              (q : Equiv.Perm (Quotient s)) b) := by
  let q : quotientImage D s hInv := ⟨blockHom D s hInv g, ⟨g, rfl⟩⟩
  refine ⟨q, ?_⟩
  intro b
  let k : baseStabilizer D s hInv x₀ := localStabilizer D s hInv x₀ htrans g b
  let p : baseImage D s hInv x₀ := ⟨fiberHom D s hInv x₀ k, ⟨k, rfl⟩⟩
  refine ⟨p, ?_⟩
  intro x
  exact transporter_equation D s hInv x₀ htrans g b x

/-- The quotient image is soluble as an actual image of D. -/
theorem quotientImage_isSolvable [Group.IsSolvable D] :
    Group.IsSolvable (quotientImage D s hInv) :=
  Group.isSolvable_of_surjective (blockHom D s hInv).rangeRestrict_surjective

/-- The base image is soluble as an image of a subgroup of D. -/
theorem baseImage_isSolvable [Group.IsSolvable D] :
    Group.IsSolvable (baseImage D s hInv x₀) := by
  have hinj : Function.Injective (baseStabilizer D s hInv x₀).subtype :=
    Subtype.val_injective
  letI : Group.IsSolvable (baseStabilizer D s hInv x₀) :=
    Group.isSolvable_of_isSolvable_injective hinj
  exact Group.isSolvable_of_surjective (fiberHom D s hInv x₀).rangeRestrict_surjective

/-- Finiteness of the quotient is obtained from the actual finite domain. -/
theorem quotient_finite [Finite α] : Finite (Quotient s) := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  letI : Fintype (Quotient s) := Quotient.fintype s
  infer_instance

theorem fiber_finite [Finite α] (b : Quotient s) : Finite (Fiber s b) := by
  change Finite {x : α // block s x = b}
  infer_instance

/-- The coordinate equivalence gives the exact degree product. -/
theorem degree_product [Finite α] :
    Nat.card (Fiber s (block s x₀)) * Nat.card (Quotient s) = Nat.card α := by
  letI : Finite (Quotient s) := quotient_finite s
  letI : Finite (Fiber s (block s x₀)) := fiber_finite s (block s x₀)
  have h := Nat.card_congr (coordinates D s hInv x₀ htrans)
  simpa only [Nat.card_prod] using h

end BlockSystemCoordinates


/-!
Minimal non-diagonal invariant equivalence relations and their local primitive
factor. This is a complete source candidate, not a compilation claim.
-/

namespace MinimalInvariantRelation

variable {α : Type*}

/-- Invariance under an actual concrete permutation subgroup. -/
def Invariant (D : Subgroup (Equiv.Perm α)) (s : Setoid α) : Prop :=
  ∀ (g : D) (x y : α), s.r x y →
    s.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y)

/-- The equivalence relation contains a pair of distinct related points. -/
def NonDiagonal (s : Setoid α) : Prop :=
  ∃ x y : α, x ≠ y ∧ s.r x y

/-- Pointwise relation containment, independent of an order-instance interface. -/
def Refines (t s : Setoid α) : Prop :=
  ∀ x y : α, t.r x y → s.r x y

/-- Minimality among invariant relations that contain a distinct related pair. -/
def IsMinimal (D : Subgroup (Equiv.Perm α)) (s : Setoid α) : Prop :=
  Invariant D s ∧ NonDiagonal s ∧
    ∀ t : Setoid α, Invariant D t → NonDiagonal t → Refines t s → t = s

/-- Related ordered pairs provide a finite natural-number minimization measure. -/
noncomputable def relationPairs [Fintype α] (s : Setoid α) : Finset (α × α) := by
  classical
  exact Finset.univ.filter (fun z => s.r z.1 z.2)

theorem mem_relationPairs [Fintype α] (s : Setoid α) (x y : α) :
    (x, y) ∈ relationPairs s ↔ s.r x y := by
  classical
  simp [relationPairs]

theorem relationPairs_subset [Fintype α] (t s : Setoid α) (h : Refines t s) :
    relationPairs t ⊆ relationPairs s := by
  intro z hz
  exact (mem_relationPairs s z.1 z.2).2
    (h z.1 z.2 ((mem_relationPairs t z.1 z.2).1 hz))

/-- A refinement with no fewer related pairs must be the same relation. -/
theorem eq_of_refines_card_le [Fintype α] (t s : Setoid α)
    (h : Refines t s) (hcard : (relationPairs s).card ≤ (relationPairs t).card) :
    t = s := by
  classical
  have heq : relationPairs t = relationPairs s :=
    Finset.eq_of_subset_of_card_le (relationPairs_subset t s h) hcard
  apply Setoid.ext
  intro x y
  calc
    t.r x y ↔ (x, y) ∈ relationPairs t := (mem_relationPairs t x y).symm
    _ ↔ (x, y) ∈ relationPairs s := by rw [heq]
    _ ↔ s.r x y := mem_relationPairs s x y

/--
Existence is proved by minimizing the finite number of related ordered pairs.
No minimal relation or finite-order selection theorem is assumed.
-/
theorem exists_minimal [Finite α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) : ∃ s : Setoid α, IsMinimal D s := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  let full : Setoid α := {
    r := fun _ _ => True
    iseqv := {
      refl := fun _ => True.intro
      symm := fun {x y} _ => True.intro
      trans := fun {x y z} _ _ => True.intro
    }
  }
  have hfullInv : Invariant D full := by
    intro g x y h
    trivial
  have hfullNe : NonDiagonal full := by
    obtain ⟨x, y, hxy⟩ := (inferInstance : Nontrivial α)
    exact ⟨x, y, hxy, True.intro⟩
  have hex : ∃ n : ℕ, ∃ s : Setoid α,
      (Invariant D s ∧ NonDiagonal s) ∧ (relationPairs s).card = n :=
    ⟨(relationPairs full).card, full, ⟨hfullInv, hfullNe⟩, rfl⟩
  obtain ⟨s, hs, hsize⟩ := Nat.find_spec hex
  refine ⟨s, hs.1, hs.2, ?_⟩
  intro t htInv htNe htRef
  apply eq_of_refines_card_le t s htRef
  by_contra hlt
  have hsmaller : (relationPairs t).card < Nat.find hex := by omega
  exact Nat.find_min hex hsmaller ⟨t, ⟨htInv, htNe⟩, rfl⟩

section UniformCoordinates

variable {β ι : Type*}

/-- Lift the same local relation to each coordinate fiber, then through e. -/
def liftSetoid (e : (β × ι) ≃ α) (t : Setoid β) : Setoid α where
  r x y := (e.symm x).2 = (e.symm y).2 ∧ t.r (e.symm x).1 (e.symm y).1
  iseqv := {
    refl := fun x => ⟨rfl, t.iseqv.refl _⟩
    symm := fun {x y} h => ⟨h.1.symm, t.iseqv.symm h.2⟩
    trans := fun {x y z} h k => ⟨h.1.trans k.1, t.iseqv.trans h.2 k.2⟩
  }

theorem liftSetoid_apply (e : (β × ι) ≃ α) (t : Setoid β) (u v : β × ι) :
    (liftSetoid e t).r (e u) (e v) ↔ u.2 = v.2 ∧ t.r u.1 v.1 := by
  simp [liftSetoid]

/-- A non-diagonal local relation stays non-diagonal in any chosen fiber. -/
theorem liftSetoid_nonDiagonal (e : (β × ι) ≃ α) (t : Setoid β)
    (b₀ : ι) (ht : NonDiagonal t) : NonDiagonal (liftSetoid e t) := by
  obtain ⟨x, y, hxy, htxy⟩ := ht
  refine ⟨e (x, b₀), e (y, b₀), ?_, ?_⟩
  · intro h
    exact hxy (congrArg Prod.fst (e.injective h))
  · exact (liftSetoid_apply e t (x, b₀) (y, b₀)).2 ⟨rfl, htxy⟩

/-- The lift refines precisely the relation whose classes are coordinate fibers. -/
theorem liftSetoid_refines (s : Setoid α) (e : (β × ι) ≃ α)
    (hSame : ∀ u v : β × ι, s.r (e u) (e v) ↔ u.2 = v.2)
    (t : Setoid β) : Refines (liftSetoid e t) s := by
  intro a b hab
  obtain ⟨u, rfl⟩ := e.surjective a
  obtain ⟨v, rfl⟩ := e.surjective b
  exact (hSame u v).2 ((liftSetoid_apply e t u v).1 hab).1

/--
Uniform local components in P make the lifted relation D-invariant.
The transporter equation is the hypothesis; invariance of the lift is proved.
-/
theorem liftSetoid_invariant
    (D : Subgroup (Equiv.Perm α)) (P : Subgroup (Equiv.Perm β))
    (Q : Subgroup (Equiv.Perm ι)) (e : (β × ι) ≃ α)
    (hLocal : ∀ g : D, ∃ q : Q, ∀ b : ι, ∃ p : P, ∀ x : β,
      (g : Equiv.Perm α) (e (x, b)) =
        e ((p : Equiv.Perm β) x, (q : Equiv.Perm ι) b))
    (t : Setoid β) (ht : Invariant P t) : Invariant D (liftSetoid e t) := by
  intro g a b hab
  obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective b
  have hxy : i = j ∧ t.r x y := (liftSetoid_apply e t (x, i) (y, j)).1 hab
  rcases hxy with ⟨hij, hxy⟩
  subst j
  obtain ⟨q, hq⟩ := hLocal g
  obtain ⟨p, hp⟩ := hq i
  rw [hp x, hp y]
  exact (liftSetoid_apply e t
    ((p : Equiv.Perm β) x, (q : Equiv.Perm ι) i)
    ((p : Equiv.Perm β) y, (q : Equiv.Perm ι) i)).2 ⟨rfl, ht p x y hxy⟩

/--
Minimality of the original relation forces every non-diagonal invariant local
relation to be universal. Transitivity of P is supplied separately by the block
stabilizer construction when this result is used to prove primitivity.
-/
theorem base_relation_universal_of_minimal
    (D : Subgroup (Equiv.Perm α)) (P : Subgroup (Equiv.Perm β))
    (Q : Subgroup (Equiv.Perm ι)) (s : Setoid α) (hMin : IsMinimal D s)
    (e : (β × ι) ≃ α)
    (hSame : ∀ u v : β × ι, s.r (e u) (e v) ↔ u.2 = v.2)
    (hLocal : ∀ g : D, ∃ q : Q, ∀ b : ι, ∃ p : P, ∀ x : β,
      (g : Equiv.Perm α) (e (x, b)) =
        e ((p : Equiv.Perm β) x, (q : Equiv.Perm ι) b))
    (b₀ : ι) (t : Setoid β) (htInv : Invariant P t) (htNe : NonDiagonal t) :
    ∀ u v : β, t.r u v := by
  have hLiftInv : Invariant D (liftSetoid e t) :=
    liftSetoid_invariant D P Q e hLocal t htInv
  have hLiftNe : NonDiagonal (liftSetoid e t) :=
    liftSetoid_nonDiagonal e t b₀ htNe
  have hLiftRef : Refines (liftSetoid e t) s := liftSetoid_refines s e hSame t
  have hEq : liftSetoid e t = s := hMin.2.2 _ hLiftInv hLiftNe hLiftRef
  intro u v
  have hs : s.r (e (u, b₀)) (e (v, b₀)) := (hSame (u, b₀) (v, b₀)).2 rfl
  have ht : (liftSetoid e t).r (e (u, b₀)) (e (v, b₀)) := by
    rw [hEq]
    exact hs
  exact ((liftSetoid_apply e t (u, b₀) (v, b₀)).1 ht).2

end UniformCoordinates

end MinimalInvariantRelation


namespace MinimalBlockPrimitive

open BlockSystemCoordinates MinimalInvariantRelation

variable {α : Type*}

/-- The actual coordinates retain the quotient block as their second coordinate. -/
theorem coordinates_block
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (z : Fiber s (block s x₀) × Quotient s) :
    block s (coordinates D s hInv x₀ htrans z) = z.2 :=
  transporter_maps D s hInv x₀ htrans z.2 z.1

/-- Relatedness in s is exactly equality of the block coordinate. -/
theorem coordinates_same_block
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (u v : Fiber s (block s x₀) × Quotient s) :
    s.r (coordinates D s hInv x₀ htrans u) (coordinates D s hInv x₀ htrans v) ↔
      u.2 = v.2 := by
  constructor
  · intro h
    have hq : block s (coordinates D s hInv x₀ htrans u) =
        block s (coordinates D s hInv x₀ htrans v) := Quotient.sound h
    rw [coordinates_block D s hInv x₀ htrans u,
      coordinates_block D s hInv x₀ htrans v] at hq
    exact hq
  · intro h
    apply Quotient.exact
    change block s (coordinates D s hInv x₀ htrans u) =
      block s (coordinates D s hInv x₀ htrans v)
    rw [coordinates_block D s hInv x₀ htrans u,
      coordinates_block D s hInv x₀ htrans v, h]

/-- Every base fiber is nontrivial when the transitive relation is non-diagonal. -/
theorem baseFiber_nontrivial
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hNe : NonDiagonal s) : Nontrivial (Fiber s (block s x₀)) := by
  let e := coordinates D s hInv x₀ htrans
  obtain ⟨a, b, hab, hs⟩ := hNe
  have hs' : s.r (e (e.symm a)) (e (e.symm b)) := by
    simpa only [Equiv.apply_symm_apply] using hs
  have hblock : (e.symm a).2 = (e.symm b).2 :=
    (coordinates_same_block D s hInv x₀ htrans (e.symm a) (e.symm b)).1 hs'
  refine ⟨⟨(e.symm a).1, (e.symm b).1, ?_⟩⟩
  intro hfirst
  exact hab (e.symm.injective (Prod.ext hfirst hblock))

/--
The actual base-stabilizer image is primitive for a minimal non-diagonal
invariant relation. The local components are obtained from the group action.
-/
theorem baseImage_isPrimitive
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hMin : IsMinimal D s) :
    PrimitiveSolubleAction.IsPrimitive (baseImage D s hInv x₀) := by
  refine ⟨baseImage_transitive D s hInv x₀ htrans, ?_⟩
  intro t htInv htNe u v
  exact base_relation_universal_of_minimal D
    (baseImage D s hInv x₀) (quotientImage D s hInv) s hMin
    (coordinates D s hInv x₀ htrans)
    (coordinates_same_block D s hInv x₀ htrans)
    (uniform_transporter_equations D s hInv x₀ htrans)
    (block s x₀) t htInv htNe u v

/-- Non-diagonality supplies the bottom degree bound needed for factor chains. -/
theorem base_degree_two_le [Finite α]
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hNe : NonDiagonal s) : 2 ≤ Nat.card (Fiber s (block s x₀)) := by
  classical
  letI : Finite (Fiber s (block s x₀)) := fiber_finite s (block s x₀)
  letI : Nontrivial (Fiber s (block s x₀)) :=
    baseFiber_nontrivial D s hInv x₀ htrans hNe
  letI : Fintype (Fiber s (block s x₀)) := Fintype.ofFinite _
  have h : 1 < Fintype.card (Fiber s (block s x₀)) := Fintype.one_lt_card
  simpa only [Nat.card_eq_fintype_card] using h

/-- The quotient contains the block of the specified base point. -/
theorem quotient_degree_pos [Finite α] (s : Setoid α) (x₀ : α) :
    0 < Nat.card (Quotient s) := by
  classical
  letI : Finite (Quotient s) := quotient_finite s
  letI : Fintype (Quotient s) := Fintype.ofFinite _
  have h : 0 < Fintype.card (Quotient s) :=
    Fintype.card_pos_iff.mpr ⟨block s x₀⟩
  simpa only [Nat.card_eq_fintype_card] using h

/-- The quotient degree strictly decreases, including the one-block case. -/
theorem quotient_degree_lt [Finite α]
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hNe : NonDiagonal s) : Nat.card (Quotient s) < Nat.card α := by
  have hbase : 2 ≤ Nat.card (Fiber s (block s x₀)) :=
    base_degree_two_le D s hInv x₀ htrans hNe
  have hpos : 0 < Nat.card (Quotient s) := quotient_degree_pos s x₀
  have hprod := degree_product D s hInv x₀ htrans
  have hdouble : 2 * Nat.card (Quotient s) ≤ Nat.card α := by
    calc
      2 * Nat.card (Quotient s) ≤
          Nat.card (Fiber s (block s x₀)) * Nat.card (Quotient s) :=
        Nat.mul_le_mul_right (Nat.card (Quotient s)) hbase
      _ = Nat.card α := hprod
  omega

/--
A minimal relation and its actual nontrivial primitive bottom action are derived
from the finite transitive action. Minimality is not an input to this theorem.
-/
theorem exists_minimal_primitive_block [Finite α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α))
    (htrans : PrimitiveSolubleAction.IsTransitive D) (x₀ : α) :
    ∃ (s : Setoid α) (hInv : Invariant D s),
      IsMinimal D s ∧ Nontrivial (Fiber s (block s x₀)) ∧
      PrimitiveSolubleAction.IsPrimitive (baseImage D s hInv x₀) := by
  obtain ⟨s, hs⟩ := exists_minimal D
  exact ⟨s, hs.1, hs,
    baseFiber_nontrivial D s hs.1 x₀ htrans hs.2.1,
    baseImage_isPrimitive D s hs.1 x₀ htrans hs⟩

/--
The soluble case packages the actual primitive local group, soluble transitive
quotient, degree product, and strict quotient decrease for recursive use.
-/
theorem exists_minimal_soluble_primitive_decomposition [Finite α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (htrans : PrimitiveSolubleAction.IsTransitive D) (x₀ : α) :
    ∃ (s : Setoid α) (hInv : Invariant D s),
      IsMinimal D s ∧
      Nontrivial (Fiber s (block s x₀)) ∧
      PrimitiveSolubleAction.IsPrimitive (baseImage D s hInv x₀) ∧
      Group.IsSolvable (baseImage D s hInv x₀) ∧
      PrimitiveSolubleAction.IsTransitive (quotientImage D s hInv) ∧
      Group.IsSolvable (quotientImage D s hInv) ∧
      2 ≤ Nat.card (Fiber s (block s x₀)) ∧
      0 < Nat.card (Quotient s) ∧
      Nat.card (Quotient s) < Nat.card α ∧
      Nat.card (Fiber s (block s x₀)) * Nat.card (Quotient s) = Nat.card α := by
  obtain ⟨s, hs⟩ := exists_minimal D
  exact ⟨s, hs.1, hs,
    baseFiber_nontrivial D s hs.1 x₀ htrans hs.2.1,
    baseImage_isPrimitive D s hs.1 x₀ htrans hs,
    baseImage_isSolvable D s hs.1 x₀,
    quotientImage_transitive D s hs.1 htrans,
    quotientImage_isSolvable D s hs.1,
    base_degree_two_le D s hs.1 x₀ htrans hs.2.1,
    quotient_degree_pos s x₀,
    quotient_degree_lt D s hs.1 x₀ htrans hs.2.1,
    degree_product D s hs.1 x₀ htrans⟩

end MinimalBlockPrimitive
