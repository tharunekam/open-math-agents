import Mathlib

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
