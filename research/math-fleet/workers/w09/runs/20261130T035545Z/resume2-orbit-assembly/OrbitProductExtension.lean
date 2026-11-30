/-!
Actual products of orbit containers on a dependent sum.
Candidate source only: no compiler or kernel result is asserted.
-/

namespace OrbitContainerAssembly

open scoped Classical
open TranslationNormalizerAffine

universe u v w

/-- A finite dependent product of soluble groups is soluble. -/
theorem fin_pi_isSolvable (n : ℕ) :
    ∀ (G : Fin n → Type u) [∀ i, Group (G i)] [∀ i, Group.IsSolvable (G i)],
      Group.IsSolvable (∀ i, G i) := by
  induction n with
  | zero =>
      intro G _ _
      apply Group.isSolvable_of_comm
      intro a b
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      intro G _ _
      letI : Group.IsSolvable (∀ i : Fin n, G i.succ) := ih (fun i => G i.succ)
      let headInclusion : G 0 →* (∀ i : Fin (n + 1), G i) := {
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
            change (1 : G j.succ) = 1 * 1
            simp
      }
      let tailProjection : (∀ i : Fin (n + 1), G i) →* (∀ i : Fin n, G i.succ) := {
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
          exact (congrArg (fun z : ∀ k : Fin n, G k.succ => z j) ht).symm
      exact Group.isSolvable_of_ker_le_range headInclusion tailProjection hkernel

theorem finite_pi_isSolvable (ι : Type u) (G : ι → Type v)
    [Finite ι] [∀ i, Group (G i)] [∀ i, Group.IsSolvable (G i)] :
    Group.IsSolvable (∀ i, G i) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  letI : Group.IsSolvable (∀ j : Fin (Fintype.card ι), G (e.symm j)) :=
    fin_pi_isSolvable (Fintype.card ι) (fun j => G (e.symm j))
  let push : (∀ i, G i) →* (∀ j : Fin (Fintype.card ι), G (e.symm j)) := {
    toFun := fun f j => f (e.symm j)
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  have hinj : Function.Injective push := by
    intro f g h
    funext i
    have hi := congrArg
      (fun z : ∀ j : Fin (Fintype.card ι), G (e.symm j) => z (e i)) h
    change f (e.symm (e i)) = g (e.symm (e i)) at hi
    simpa only [e.symm_apply_apply] using hi
  exact Group.isSolvable_of_isSolvable_injective hinj

section ProductAction

variable {ι : Type u} {β : ι → Type v}
variable (H : ∀ i, Subgroup (Equiv.Perm (β i)))

def fiberHom : (∀ i, H i) →* Equiv.Perm (Sigma β) where
  toFun p := LabelledPartitionCount.fiberPermutation (fun i => (p i : Equiv.Perm (β i)))
  map_one' := by
    apply Equiv.ext
    rintro ⟨i, x⟩
    rfl
  map_mul' p q := by
    apply Equiv.ext
    rintro ⟨i, x⟩
    rfl

theorem fiberHom_injective : Function.Injective (fiberHom H) := by
  intro p q h
  have hperm : (fun i => (p i : Equiv.Perm (β i))) =
      (fun i => (q i : Equiv.Perm (β i))) :=
    LabelledPartitionCount.fiberPermutation_injective h
  funext i
  exact Subtype.ext (congrFun hperm i)

def productContainer : Subgroup (Equiv.Perm (Sigma β)) := (fiberHom H).range

theorem mem_productContainer (f : Equiv.Perm (Sigma β)) :
    f ∈ productContainer H ↔
      ∃ p : ∀ i, H i, ∀ (i : ι) (x : β i),
        f ⟨i, x⟩ = ⟨i, (p i : Equiv.Perm (β i)) x⟩ := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, fun _ _ => rfl⟩
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    apply Equiv.ext
    rintro ⟨i, x⟩
    exact (hp i x).symm

def productOnto : (∀ i, H i) →* productContainer H where
  toFun p := ⟨fiberHom H p, ⟨p, rfl⟩⟩
  map_one' := Subtype.ext (fiberHom H).map_one
  map_mul' p q := Subtype.ext ((fiberHom H).map_mul p q)

theorem productOnto_surjective : Function.Surjective (productOnto H) := by
  rintro ⟨f, p, hp⟩
  exact ⟨p, Subtype.ext hp⟩

theorem productContainer_isSolvable [Finite ι] [∀ i, Group.IsSolvable (H i)] :
    Group.IsSolvable (productContainer H) := by
  letI : Group.IsSolvable (∀ i, H i) := finite_pi_isSolvable ι (fun i => H i)
  exact Group.isSolvable_of_surjective (productOnto_surjective H)

/-- With transitive local factors, the actual product orbits are exactly
the fibers; this does not assert that an arbitrary subgroup has these orbits. -/
theorem productContainer_orbit_iff
    (htrans : ∀ i (x y : β i), ∃ g : H i, (g : Equiv.Perm (β i)) x = y)
    (x y : Sigma β) :
    (∃ g : productContainer H, (g : Equiv.Perm (Sigma β)) x = y) ↔ x.1 = y.1 := by
  classical
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨p, hp⟩ := g.2
    have hi : (fiberHom H p ⟨i, x⟩).1 = j := by
      rw [hp]
      exact congrArg Sigma.fst hg
    exact hi
  · intro hij
    cases hij
    obtain ⟨k, hk⟩ := htrans i x y
    let p : ∀ j, H j := Function.update (fun _ => 1) i k
    refine ⟨⟨fiberHom H p, ⟨p, rfl⟩⟩, ?_⟩
    change (Sigma.mk i ((p i : Equiv.Perm (β i)) x) : Sigma β) = Sigma.mk i y
    have hp : p i = k := by simp [p]
    rw [hp, hk]

end ProductAction

end OrbitContainerAssembly
