import Mathlib

/-! Standalone block-system wreath embedding bundle.
The frozen concrete wreath body and block-coordinate body occur exactly once.
No Lean elaboration or kernel-acceptance claim is made. -/


/-!
Concrete imprimitive wreath actions and a kernel-based solvability proof.

The local action is (x,b) ↦ (p_b x,q b), with every p_b in the same P.
This is a source candidate, not a compilation or kernel-validation claim.
See DEVELOPMENT.md for the exact API provenance and remaining checks.
-/

namespace ConcreteWreathAction

section Action

variable {α β : Type*}
variable (P : Subgroup (Equiv.Perm α)) (Q : Subgroup (Equiv.Perm β))

/-- An input-block-indexed local permutation family and a top permutation. -/
def action (p : β → P) (q : Q) : Equiv.Perm (α × β) where
  toFun z := (((p z.2 : P) : Equiv.Perm α) z.1, (q : Equiv.Perm β) z.2)
  invFun z :=
    (((p ((q : Equiv.Perm β).symm z.2) : Equiv.Perm α).symm) z.1,
      (q : Equiv.Perm β).symm z.2)
  left_inv z := by
    rcases z with ⟨x, b⟩
    simp
  right_inv z := by
    rcases z with ⟨x, b⟩
    simp

theorem action_apply (p : β → P) (q : Q) (x : α) (b : β) :
    action P Q p q (x, b) =
      (((p b : P) : Equiv.Perm α) x, (q : Equiv.Perm β) b) := rfl

theorem action_one : action P Q (fun _ => 1) 1 = 1 := by
  apply Equiv.ext
  rintro ⟨x, b⟩
  rfl

theorem action_mul (p r : β → P) (q s : Q) :
    action P Q p q * action P Q r s =
      action P Q (fun b => p ((s : Equiv.Perm β) b) * r b) (q * s) := by
  apply Equiv.ext
  rintro ⟨x, b⟩
  rfl

theorem action_inv (p : β → P) (q : Q) :
    (action P Q p q)⁻¹ =
      action P Q (fun b => (p ((q : Equiv.Perm β).symm b))⁻¹) q⁻¹ := by
  apply Equiv.ext
  rintro ⟨x, b⟩
  rfl

theorem action_mul_one (p r : β → P) :
    action P Q p 1 * action P Q r 1 = action P Q (p * r) 1 := by
  apply Equiv.ext
  rintro ⟨x, b⟩
  rfl

/-- The concrete subgroup of permutations with one common local factor P. -/
def wreath : Subgroup (Equiv.Perm (α × β)) where
  carrier := {g | ∃ q : Q, ∃ p : β → P, g = action P Q p q}
  one_mem' := ⟨1, fun _ => 1, (action_one P Q).symm⟩
  mul_mem' := by
    intro g h hg hh
    obtain ⟨q, p, rfl⟩ := hg
    obtain ⟨s, r, rfl⟩ := hh
    exact ⟨q * s, fun b => p ((s : Equiv.Perm β) b) * r b,
      action_mul P Q p r q s⟩
  inv_mem' := by
    intro g hg
    obtain ⟨q, p, rfl⟩ := hg
    exact ⟨q⁻¹, fun b => (p ((q : Equiv.Perm β).symm b))⁻¹,
      action_inv P Q p q⟩

theorem action_mem (p : β → P) (q : Q) : action P Q p q ∈ wreath P Q :=
  ⟨q, p, rfl⟩

/-- A blockwise transporter formula gives actual membership in the subgroup. -/
theorem mem_of_local_components (g : Equiv.Perm (α × β))
    (h : ∃ q : Q, ∀ b : β, ∃ p : P, ∀ x : α,
      g (x, b) = ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)) :
    g ∈ wreath P Q := by
  classical
  obtain ⟨q, hq⟩ := h
  choose p hp using hq
  refine ⟨q, p, ?_⟩
  apply Equiv.ext
  rintro ⟨x, b⟩
  exact hp b x

/-- Local parameters are recoverable without a nonemptiness assumption. -/
theorem base_eq_of_action_eq (p r : β → P) (q s : Q)
    (h : action P Q p q = action P Q r s) : p = r := by
  funext b
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact congrArg (fun g : Equiv.Perm (α × β) => (g (x, b)).1) h

/-- Recovering the top parameter needs a point in the local action domain. -/
theorem top_eq_of_action_eq [Nonempty α] (p r : β → P) (q s : Q)
    (h : action P Q p q = action P Q r s) : q = s := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  apply Subtype.ext
  apply Equiv.ext
  intro b
  exact congrArg (fun g : Equiv.Perm (α × β) => (g (x₀, b)).2) h

theorem action_parameters_injective [Nonempty α] :
    Function.Injective (fun t : (β → P) × Q => action P Q t.1 t.2) := by
  rintro ⟨p, q⟩ ⟨r, s⟩ h
  exact Prod.ext (base_eq_of_action_eq P Q p r q s h)
    (top_eq_of_action_eq P Q p r q s h)

/-- Transitivity uses a constant local family; it needs no finite index set. -/
theorem wreath_transitive
    (hP : ∀ x y : α, ∃ p : P, (p : Equiv.Perm α) x = y)
    (hQ : ∀ b c : β, ∃ q : Q, (q : Equiv.Perm β) b = c) :
    ∀ u v : α × β, ∃ g : wreath P Q, (g : Equiv.Perm (α × β)) u = v := by
  rintro ⟨x, b⟩ ⟨y, c⟩
  obtain ⟨p, hp⟩ := hP x y
  obtain ⟨q, hq⟩ := hQ b c
  refine ⟨⟨action P Q (fun _ => p) q, action_mem P Q _ q⟩, ?_⟩
  change ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b) = (y, c)
  rw [hp, hq]

noncomputable def chosenTop (g : wreath P Q) : Q :=
  Classical.choose g.2

private theorem exists_base_for_chosenTop (g : wreath P Q) :
    ∃ p : β → P, (g : Equiv.Perm (α × β)) = action P Q p (chosenTop P Q g) :=
  Classical.choose_spec g.2

noncomputable def chosenBase (g : wreath P Q) : β → P :=
  Classical.choose (exists_base_for_chosenTop P Q g)

theorem chosen_representation (g : wreath P Q) :
    (g : Equiv.Perm (α × β)) =
      action P Q (chosenBase P Q g) (chosenTop P Q g) :=
  Classical.choose_spec (exists_base_for_chosenTop P Q g)

private theorem chosenBase_one : chosenBase P Q (1 : wreath P Q) = 1 := by
  apply base_eq_of_action_eq P Q _ _ (chosenTop P Q 1) 1
  exact (chosen_representation P Q 1).symm.trans (action_one P Q).symm

private theorem chosenTop_eq_of_representation [Nonempty α]
    (g : wreath P Q) (p : β → P) (q : Q)
    (h : (g : Equiv.Perm (α × β)) = action P Q p q) :
    chosenTop P Q g = q :=
  top_eq_of_action_eq P Q _ p _ q ((chosen_representation P Q g).symm.trans h)

/-- The genuine quotient-coordinate homomorphism on a nonempty local domain. -/
noncomputable def topProjection [Nonempty α] : wreath P Q →* Q where
  toFun := chosenTop P Q
  map_one' := chosenTop_eq_of_representation P Q 1 (fun _ => 1) 1
    (action_one P Q).symm
  map_mul' g h := by
    apply chosenTop_eq_of_representation P Q (g * h)
      (fun b => chosenBase P Q g ((chosenTop P Q h : Equiv.Perm β) b) * chosenBase P Q h b)
      (chosenTop P Q g * chosenTop P Q h)
    change (g : Equiv.Perm (α × β)) * (h : Equiv.Perm (α × β)) = _
    rw [chosen_representation P Q g, chosen_representation P Q h,
      action_mul]

theorem topProjection_action [Nonempty α] (p : β → P) (q : Q) :
    topProjection P Q ⟨action P Q p q, action_mem P Q p q⟩ = q :=
  chosenTop_eq_of_representation P Q _ p q rfl

theorem topProjection_surjective [Nonempty α] :
    Function.Surjective (topProjection P Q) := by
  intro q
  exact ⟨⟨action P Q (fun _ => 1) q, action_mem P Q _ q⟩,
    topProjection_action P Q _ q⟩

theorem kernel_representation [Nonempty α] (g : (topProjection P Q).ker) :
    (g.1 : Equiv.Perm (α × β)) = action P Q (chosenBase P Q g.1) 1 := by
  have htop : chosenTop P Q g.1 = 1 := g.2
  simpa only [htop] using chosen_representation P Q g.1

/-- The top kernel embeds into the pointwise group of local components. -/
noncomputable def kernelBaseHom [Nonempty α] :
    (topProjection P Q).ker →* (β → P) where
  toFun g := chosenBase P Q g.1
  map_one' := chosenBase_one P Q
  map_mul' g h := by
    apply base_eq_of_action_eq P Q _ _ (1 : Q) 1
    calc
      action P Q (chosenBase P Q (g * h).1) 1 =
          ((g * h).1 : Equiv.Perm (α × β)) := (kernel_representation P Q (g * h)).symm
      _ = (g.1 : Equiv.Perm (α × β)) * (h.1 : Equiv.Perm (α × β)) := rfl
      _ = action P Q (chosenBase P Q g.1) 1 *
          action P Q (chosenBase P Q h.1) 1 := by
            rw [kernel_representation P Q g, kernel_representation P Q h]
      _ = action P Q (chosenBase P Q g.1 * chosenBase P Q h.1) 1 :=
        action_mul_one P Q _ _

theorem kernelBaseHom_injective [Nonempty α] :
    Function.Injective (kernelBaseHom P Q) := by
  intro g h heq
  have hb : chosenBase P Q g.1 = chosenBase P Q h.1 := heq
  apply Subtype.ext
  apply Subtype.ext
  calc
    (g.1 : Equiv.Perm (α × β)) = action P Q (chosenBase P Q g.1) 1 :=
      kernel_representation P Q g
    _ = action P Q (chosenBase P Q h.1) 1 := by rw [hb]
    _ = (h.1 : Equiv.Perm (α × β)) := (kernel_representation P Q h).symm

end Action

section Coordinates

variable {α β γ : Type*}
variable (P : Subgroup (Equiv.Perm α)) (Q : Subgroup (Equiv.Perm β))

/-- Transport from an arbitrary action domain to the common block coordinates. -/
def coordinate (e : (α × β) ≃ γ) (g : Equiv.Perm γ) : Equiv.Perm (α × β) :=
  (e.trans g).trans e.symm

theorem coordinate_intertwines (e : (α × β) ≃ γ) (g : Equiv.Perm γ) (z : α × β) :
    e (coordinate e g z) = g (e z) := e.apply_symm_apply _

def coordinateHom (e : (α × β) ≃ γ) : Equiv.Perm γ →* Equiv.Perm (α × β) where
  toFun := coordinate e
  map_one' := by
    apply Equiv.ext
    intro z
    exact e.symm_apply_apply z
  map_mul' g h := by
    apply Equiv.ext
    intro z
    change e.symm (g (h (e z))) = e.symm (g (e (e.symm (h (e z)))))
    rw [e.apply_symm_apply]

theorem coordinate_injective (e : (α × β) ≃ γ) : Function.Injective (coordinate e) := by
  intro g h heq
  apply Equiv.ext
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  have hz := congrArg (fun f : Equiv.Perm (α × β) => e (f z)) heq
  simpa only [coordinate_intertwines] using hz

/-- The explicit transporter equation supplies a member of the wreath subgroup. -/
theorem coordinate_mem (e : (α × β) ≃ γ) (g : Equiv.Perm γ) (q : Q)
    (h : ∀ b : β, ∃ p : P, ∀ x : α,
      g (e (x, b)) = e ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)) :
    coordinate e g ∈ wreath P Q := by
  apply mem_of_local_components P Q
  refine ⟨q, ?_⟩
  intro b
  obtain ⟨p, hp⟩ := h b
  refine ⟨p, ?_⟩
  intro x
  apply e.injective
  exact (coordinate_intertwines e g (x, b)).trans (hp x)

theorem coordinate_subgroup_le (D : Subgroup (Equiv.Perm γ)) (e : (α × β) ≃ γ)
    (h : ∀ g : D, ∃ q : Q, ∀ b : β, ∃ p : P, ∀ x : α,
      (g : Equiv.Perm γ) (e (x, b)) =
        e ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)) :
    D.map (coordinateHom e) ≤ wreath P Q := by
  rintro g ⟨d, hd, rfl⟩
  obtain ⟨q, hq⟩ := h ⟨d, hd⟩
  exact coordinate_mem P Q e d q hq

/-- A faithful homomorphism, with the uniform P requirement in its hypothesis. -/
noncomputable def transporterHom
    (D : Subgroup (Equiv.Perm γ)) (e : (α × β) ≃ γ)
    (h : ∀ g : D, ∃ q : Q, ∀ b : β, ∃ p : P, ∀ x : α,
      (g : Equiv.Perm γ) (e (x, b)) =
        e ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)) :
    D →* wreath P Q where
  toFun g := ⟨coordinate e (g : Equiv.Perm γ), by
    obtain ⟨q, hq⟩ := h g
    exact coordinate_mem P Q e (g : Equiv.Perm γ) q hq⟩
  map_one' := by
    apply Subtype.ext
    exact (coordinateHom e).map_one
  map_mul' g k := by
    apply Subtype.ext
    exact (coordinateHom e).map_mul (g : Equiv.Perm γ) (k : Equiv.Perm γ)

theorem transporterHom_injective
    (D : Subgroup (Equiv.Perm γ)) (e : (α × β) ≃ γ)
    (h : ∀ g : D, ∃ q : Q, ∀ b : β, ∃ p : P, ∀ x : α,
      (g : Equiv.Perm γ) (e (x, b)) =
        e ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)) :
    Function.Injective (transporterHom P Q D e h) := by
  intro g k heq
  apply Subtype.ext
  apply coordinate_injective e
  exact congrArg Subtype.val heq

end Coordinates

section Solvability

/-- Finite products of one soluble group, proved by a head/tail exact sequence. -/
theorem fin_function_isSolvable (G : Type*) [Group G] [Group.IsSolvable G] (n : ℕ) :
    Group.IsSolvable (Fin n → G) := by
  induction n with
  | zero =>
      let collapse : G →* (Fin 0 → G) := {
        toFun := fun _ _ => 1
        map_one' := rfl
        map_mul' := fun _ _ => by
          funext i
          exact Fin.elim0 i
      }
      have hsurj : Function.Surjective collapse := by
        intro f
        refine ⟨1, ?_⟩
        funext i
        exact Fin.elim0 i
      exact Group.isSolvable_of_surjective hsurj
  | succ n ih =>
      letI : Group.IsSolvable (Fin n → G) := ih
      let headInclusion : G →* (Fin (n + 1) → G) := {
        toFun := fun a => Fin.cases a (fun _ => 1)
        map_one' := by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            rfl
        map_mul' := fun a b => by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            change (1 : G) = 1 * 1
            simp
      }
      let tailProjection : (Fin (n + 1) → G) →* (Fin n → G) := {
        toFun := fun f i => f i.succ
        map_one' := rfl
        map_mul' := fun _ _ => rfl
      }
      have hkernel : tailProjection.ker ≤ headInclusion.range := by
        intro f hf
        refine ⟨f 0, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          have ht : tailProjection f = 1 := hf
          exact (congrArg (fun z : Fin n → G => z j) ht).symm
      exact Group.isSolvable_of_ker_le_range headInclusion tailProjection hkernel

/-- Transfer the Fin-indexed product proof along a finite indexing equivalence. -/
theorem finite_function_isSolvable (G ι : Type*)
    [Group G] [Group.IsSolvable G] [Finite ι] : Group.IsSolvable (ι → G) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  letI : Group.IsSolvable (Fin (Fintype.card ι) → G) :=
    fin_function_isSolvable G (Fintype.card ι)
  let pull : (Fin (Fintype.card ι) → G) →* (ι → G) := {
    toFun := fun f i => f (e i)
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  have hsurj : Function.Surjective pull := by
    intro f
    refine ⟨fun j => f (e.symm j), ?_⟩
    funext i
    change f (e.symm (e i)) = f i
    rw [e.symm_apply_apply]
  exact Group.isSolvable_of_surjective hsurj

/-- Solubility follows from an actual kernel embedding and a soluble target. -/
theorem isSolvable_of_kernel_embedding
    {A B K : Type*} [Group A] [Group B] [Group K]
    [Group.IsSolvable B] [Group.IsSolvable K]
    (π : A →* B) (i : π.ker →* K) (hi : Function.Injective i) :
    Group.IsSolvable A := by
  letI : Group.IsSolvable π.ker :=
    Group.isSolvable_of_isSolvable_injective hi
  apply Group.isSolvable_of_ker_le_range π.ker.subtype π
  intro a ha
  exact ⟨⟨a, ha⟩, rfl⟩

variable {α β : Type*}
variable (P : Subgroup (Equiv.Perm α)) (Q : Subgroup (Equiv.Perm β))

theorem wreath_isSolvable_of_nonempty [Nonempty α] [Finite β]
    [Group.IsSolvable P] [Group.IsSolvable Q] : Group.IsSolvable (wreath P Q) := by
  letI : Group.IsSolvable (β → P) := finite_function_isSolvable P β
  exact isSolvable_of_kernel_embedding (topProjection P Q) (kernelBaseHom P Q)
    (kernelBaseHom_injective P Q)

/-- Actual solvability from P and Q, with an explicit empty-local-domain case. -/
theorem wreath_isSolvable [Finite β]
    [Group.IsSolvable P] [Group.IsSolvable Q] : Group.IsSolvable (wreath P Q) := by
  classical
  by_cases hα : Nonempty α
  · letI : Nonempty α := hα
    exact wreath_isSolvable_of_nonempty P Q
  · let collapse : Q →* wreath P Q := {
      toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => by simp
    }
    have hsurj : Function.Surjective collapse := by
      intro g
      refine ⟨1, ?_⟩
      apply Subtype.ext
      apply Equiv.ext
      rintro ⟨x, b⟩
      exact False.elim (hα ⟨x⟩)
    exact Group.isSolvable_of_surjective hsurj

end Solvability

end ConcreteWreathAction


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

namespace BlockSystemWreathEmbedding

variable {α : Type*}
variable (D : Subgroup (Equiv.Perm α)) (s : Setoid α)
variable (hInv : ∀ (g : D) (x y : α),
  s.r x y → s.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y))
variable (x₀ : α)
variable (htrans : ∀ x y : α, ∃ g : D, (g : Equiv.Perm α) x = y)

/-- The block coordinates produce a faithful homomorphism into one concrete wreath. -/
noncomputable def embedding : D →*
    ConcreteWreathAction.wreath
      (BlockSystemCoordinates.baseImage D s hInv x₀)
      (BlockSystemCoordinates.quotientImage D s hInv) :=
  ConcreteWreathAction.transporterHom
    (BlockSystemCoordinates.baseImage D s hInv x₀)
    (BlockSystemCoordinates.quotientImage D s hInv) D
    (BlockSystemCoordinates.coordinates D s hInv x₀ htrans)
    (BlockSystemCoordinates.uniform_transporter_equations D s hInv x₀ htrans)

theorem embedding_injective : Function.Injective (embedding D s hInv x₀ htrans) :=
  ConcreteWreathAction.transporterHom_injective
    (BlockSystemCoordinates.baseImage D s hInv x₀)
    (BlockSystemCoordinates.quotientImage D s hInv) D
    (BlockSystemCoordinates.coordinates D s hInv x₀ htrans)
    (BlockSystemCoordinates.uniform_transporter_equations D s hInv x₀ htrans)

/-- The embedding is the actual conjugated action under the constructed coordinates. -/
theorem embedding_intertwines (g : D)
    (z : BlockSystemCoordinates.Fiber s (BlockSystemCoordinates.block s x₀) × Quotient s) :
    BlockSystemCoordinates.coordinates D s hInv x₀ htrans
        ((embedding D s hInv x₀ htrans g : Equiv.Perm
          (BlockSystemCoordinates.Fiber s (BlockSystemCoordinates.block s x₀) × Quotient s)) z) =
      (g : Equiv.Perm α) (BlockSystemCoordinates.coordinates D s hInv x₀ htrans z) :=
  ConcreteWreathAction.coordinate_intertwines
    (BlockSystemCoordinates.coordinates D s hInv x₀ htrans) (g : Equiv.Perm α) z

/-- Subgroup inclusion under the explicit relabelling, without assumed local data. -/
theorem transported_group_le :
    D.map (ConcreteWreathAction.coordinateHom
        (BlockSystemCoordinates.coordinates D s hInv x₀ htrans)) ≤
      ConcreteWreathAction.wreath
        (BlockSystemCoordinates.baseImage D s hInv x₀)
        (BlockSystemCoordinates.quotientImage D s hInv) :=
  ConcreteWreathAction.coordinate_subgroup_le
    (BlockSystemCoordinates.baseImage D s hInv x₀)
    (BlockSystemCoordinates.quotientImage D s hInv) D
    (BlockSystemCoordinates.coordinates D s hInv x₀ htrans)
    (BlockSystemCoordinates.uniform_transporter_equations D s hInv x₀ htrans)

/-- Transitivity of both constructed factors gives transitivity of the full container. -/
theorem container_transitive :
    ∀ u v : BlockSystemCoordinates.Fiber s (BlockSystemCoordinates.block s x₀) × Quotient s,
      ∃ g : ConcreteWreathAction.wreath
          (BlockSystemCoordinates.baseImage D s hInv x₀)
          (BlockSystemCoordinates.quotientImage D s hInv),
        (g : Equiv.Perm
          (BlockSystemCoordinates.Fiber s (BlockSystemCoordinates.block s x₀) × Quotient s))
          u = v :=
  ConcreteWreathAction.wreath_transitive
    (BlockSystemCoordinates.baseImage D s hInv x₀)
    (BlockSystemCoordinates.quotientImage D s hInv)
    (BlockSystemCoordinates.baseImage_transitive D s hInv x₀ htrans)
    (BlockSystemCoordinates.quotientImage_transitive D s hInv htrans)

/-- Actual solvability follows from D, finite block set, and the proved wreath extension. -/
theorem container_isSolvable [Finite α] [Group.IsSolvable D] :
    Group.IsSolvable (ConcreteWreathAction.wreath
      (BlockSystemCoordinates.baseImage D s hInv x₀)
      (BlockSystemCoordinates.quotientImage D s hInv)) := by
  letI : Finite (Quotient s) := BlockSystemCoordinates.quotient_finite s
  letI : Group.IsSolvable (BlockSystemCoordinates.baseImage D s hInv x₀) :=
    BlockSystemCoordinates.baseImage_isSolvable D s hInv x₀
  letI : Group.IsSolvable (BlockSystemCoordinates.quotientImage D s hInv) :=
    BlockSystemCoordinates.quotientImage_isSolvable D s hInv
  exact ConcreteWreathAction.wreath_isSolvable
    (BlockSystemCoordinates.baseImage D s hInv x₀)
    (BlockSystemCoordinates.quotientImage D s hInv)

end BlockSystemWreathEmbedding
