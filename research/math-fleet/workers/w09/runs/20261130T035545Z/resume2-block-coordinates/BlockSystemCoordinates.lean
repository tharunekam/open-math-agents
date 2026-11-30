import Mathlib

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
