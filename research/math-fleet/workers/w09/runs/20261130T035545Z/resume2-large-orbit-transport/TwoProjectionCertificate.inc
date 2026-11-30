
/-!
Concrete two-projection assembly for the subdirect/orbit recursion.

This fragment preserves the frozen transport milestone. It proves the kernel
injectivity premise from joint faithfulness, then uses actual image certificates.
It does not assume an ordinary generator count for a proper normal subgroup.
-/

namespace LargeOrbitTransport

universe u v w
variable {G : Type u} [Group G]
variable {A : Type v} [Group A] {B : Type w} [Group B]

theorem kernel_normal_explicit (π : G →* A) : π.ker.Normal := {
  conj_mem := fun n hn g => by
    change π n = 1 at hn
    change π (g * n * g⁻¹) = 1
    simp only [map_mul, map_inv, hn, mul_one, mul_inv_cancel]
}

/-- Jointly faithful projections make the second one faithful on the kernel
of the first. This is an actual elementwise proof, without a subdirect shortcut. -/
theorem second_projection_injective_on_first_kernel
    (π : G →* A) (ρ : G →* B)
    (hfaithful : Function.Injective (fun g : G => (π g, ρ g))) :
    Function.Injective (fun g : π.ker => ρ (g : G)) := by
  intro g h heq
  apply Subtype.ext
  apply hfaithful
  apply Prod.ext
  · exact (show π (g : G) = 1 from g.property).trans
      (show π (h : G) = 1 from h.property).symm
  · exact heq

/-- Assemble a certificate from the first actual image and a normal-image
certificate for its kernel in the second actual image. The cost is a+b. -/
noncomputable def certificateOfTwoProjectionImages
    (π : G →* A) (ρ : G →* B)
    (hfaithful : Function.Injective (fun g : G => (π g, ρ g)))
    {a b : ℕ}
    (firstImage : LargeOrbitSeries.Certificate
      (⊥ : Subgroup π.range) (⊤ : Subgroup π.range) a)
    (kernelImage : LargeOrbitSeries.Certificate
      (⊥ : Subgroup ρ.range) (π.ker.map ρ.rangeRestrict) b) :
    LargeOrbitSeries.Certificate (⊥ : Subgroup G) (⊤ : Subgroup G) (a + b) := by
  have hinj : Function.Injective (fun g : π.ker => ρ.rangeRestrict (g : G)) := by
    intro g h heq
    apply second_projection_injective_on_first_kernel π ρ hfaithful
    exact congrArg (fun z : ρ.range => (z : B)) heq
  have kernel : LargeOrbitSeries.Certificate (⊥ : Subgroup G) π.ker b :=
    certificateOfInjectiveNormalImage ρ.rangeRestrict ρ.rangeRestrict_surjective
      π.ker (kernel_normal_explicit π) hinj kernelImage
  exact certificateOfKernelAndRange π kernel firstImage

theorem generating_tuple_of_two_projection_certificates
    (π : G →* A) (ρ : G →* B)
    (hfaithful : Function.Injective (fun g : G => (π g, ρ g)))
    {a b : ℕ}
    (firstImage : LargeOrbitSeries.Certificate
      (⊥ : Subgroup π.range) (⊤ : Subgroup π.range) a)
    (kernelImage : LargeOrbitSeries.Certificate
      (⊥ : Subgroup ρ.range) (π.ker.map ρ.rangeRestrict) b) :
    ∃ x : Fin (a + b) → G, Subgroup.closure (Set.range x) = ⊤ :=
  (certificateOfTwoProjectionImages π ρ hfaithful firstImage kernelImage).exists_generating_tuple

end LargeOrbitTransport
