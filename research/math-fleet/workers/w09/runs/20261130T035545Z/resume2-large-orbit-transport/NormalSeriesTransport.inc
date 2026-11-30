
/-!
Transport of actual finite abelian-layer certificates.

Uncompiled source candidate. Every tuple is lifted or mapped explicitly, and
every cost is preserved as the exact natural index of the certificate.
The subgroup-restricted pullback retains conjugation by the full ambient group.
-/

namespace LargeOrbitTransport

universe u v
variable {G : Type u} [Group G] {B : Type v} [Group B]

open LargeOrbitSeries

theorem normal_comap_explicit (π : G →* B) (N : Subgroup B) (hN : N.Normal) :
    (N.comap π).Normal := {
  conj_mem := fun n hn g => by
    change π (g * n * g⁻¹) ∈ N
    simpa only [map_mul, map_inv] using hN.conj_mem (π n) hn (π g)
}

theorem normal_inf_explicit (N M : Subgroup G)
    (hN : N.Normal) (hM : M.Normal) : (N ⊓ M).Normal := {
  conj_mem := fun n hn g => ⟨hN.conj_mem n hn.1 g, hM.conj_mem n hn.2 g⟩
}

theorem normal_map_explicit (π : G →* B) (hπ : Function.Surjective π)
    (N : Subgroup G) (hN : N.Normal) : (N.map π).Normal := {
  conj_mem := by
    rintro n ⟨x, hx, rfl⟩ g
    obtain ⟨y, rfl⟩ := hπ g
    refine ⟨y * x * y⁻¹, hN.conj_mem x hx y, ?_⟩
    simp only [map_mul, map_inv]
}

/-- Direct proof of the join-image identity, with actual image witnesses. -/
theorem map_sup_explicit (π : G →* B) (L K : Subgroup G) :
    (L ⊔ K).map π = L.map π ⊔ K.map π := by
  let S : Subgroup B := L.map π ⊔ K.map π
  have hpre : L ⊔ K ≤ S.comap π := by
    apply sup_le
    · intro g hg
      exact le_sup_left ⟨g, hg, rfl⟩
    · intro g hg
      exact le_sup_right ⟨g, hg, rfl⟩
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact hpre hg
  · apply sup_le
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, le_sup_left hg, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, le_sup_right hg, rfl⟩

/-- Surjectivity is used for conjugators, not only for tuple entries. -/
theorem map_closure_conjugates_explicit (π : G →* B)
    (hπ : Function.Surjective π) {k : ℕ}
    (x : Fin k → G) (y : Fin k → B) (hxy : ∀ i, π (x i) = y i) :
    (Subgroup.closure (_root_.LargeOrbitResearch.conjugateRange x)).map π =
      Subgroup.closure (_root_.LargeOrbitResearch.conjugateRange y) := by
  let S : Subgroup B :=
    Subgroup.closure (_root_.LargeOrbitResearch.conjugateRange y)
  have hpre : Subgroup.closure (_root_.LargeOrbitResearch.conjugateRange x) ≤
      S.comap π := by
    apply Subgroup.closure_le.mpr
    rintro _ ⟨g, i, rfl⟩
    change π (g * x i * g⁻¹) ∈ S
    simpa only [map_mul, map_inv, hxy] using
      (show π g * y i * (π g)⁻¹ ∈ S from
        Subgroup.subset_closure ⟨π g, i, rfl⟩)
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact hpre hg
  · apply Subgroup.closure_le.mpr
    rintro _ ⟨b, i, rfl⟩
    obtain ⟨g, hg⟩ := hπ b
    refine ⟨g * x i * g⁻¹, Subgroup.subset_closure ⟨g, i, rfl⟩, ?_⟩
    simp only [map_mul, map_inv, hxy, hg]

/-- Generation pulls back inside an actual normal subgroup T. Kernel elements
inside T are absorbed by the lower endpoint, and all conjugators are lifted. -/
theorem pullback_generation_within (π : G →* B)
    (hπ : Function.Surjective π) (T : Subgroup G) (hT : T.Normal)
    (L K : Subgroup B) (hLK : L ≤ K) (hcover : K ≤ T.map π)
    {k : ℕ} (x : Fin k → G) (y : Fin k → B)
    (hxT : ∀ i, x i ∈ T) (hxy : ∀ i, π (x i) = y i)
    (hgen : K ≤ L ⊔ Subgroup.closure
      (_root_.LargeOrbitResearch.conjugateRange y)) :
    T ⊓ K.comap π ≤ (T ⊓ L.comap π) ⊔
      Subgroup.closure (_root_.LargeOrbitResearch.conjugateRange x) := by
  let S : Subgroup G := (T ⊓ L.comap π) ⊔
    Subgroup.closure (_root_.LargeOrbitResearch.conjugateRange x)
  have hconjT : Subgroup.closure
      (_root_.LargeOrbitResearch.conjugateRange x) ≤ T := by
    apply Subgroup.closure_le.mpr
    rintro _ ⟨g, i, rfl⟩
    exact hT.conj_mem (x i) (hxT i) g
  have hST : S ≤ T := sup_le inf_le_left hconjT
  have hLimage : L ≤ S.map π := by
    intro b hb
    obtain ⟨g, hgT, hgb⟩ := hcover (hLK hb)
    refine ⟨g, le_sup_left ⟨hgT, ?_⟩, hgb⟩
    change π g ∈ L
    rw [hgb]
    exact hb
  have hconjImage : Subgroup.closure
      (_root_.LargeOrbitResearch.conjugateRange y) ≤ S.map π := by
    rw [← map_closure_conjugates_explicit π hπ x y hxy]
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, le_sup_right hg, rfl⟩
  have hKimage : K ≤ S.map π := hgen.trans (sup_le hLimage hconjImage)
  intro g hg
  obtain ⟨h, hhS, hhπ⟩ := hKimage hg.2
  have hdiff : h⁻¹ * g ∈ T ⊓ L.comap π := by
    refine ⟨T.mul_mem (T.inv_mem (hST hhS)) hg.1, ?_⟩
    change π (h⁻¹ * g) ∈ L
    rw [map_mul, map_inv, hhπ, inv_mul_cancel]
    exact L.one_mem
  have hm : h * (h⁻¹ * g) ∈ S := S.mul_mem hhS (le_sup_left hdiff)
  have heq : h * (h⁻¹ * g) = g := by group
  exact heq ▸ hm

/-- A chosen tuple lift is defined pointwise from actual image witnesses. -/
noncomputable def liftTupleWithin (π : G →* B) (T : Subgroup G) {k : ℕ}
    (y : Fin k → B) (hcover : ∀ i, y i ∈ T.map π) : Fin k → G :=
  fun i => Classical.choose
    (show ∃ g : G, g ∈ T ∧ π g = y i from hcover i)

theorem liftTupleWithin_mem (π : G →* B) (T : Subgroup G) {k : ℕ}
    (y : Fin k → B) (hcover : ∀ i, y i ∈ T.map π) (i : Fin k) :
    liftTupleWithin π T y hcover i ∈ T :=
  (Classical.choose_spec
    (show ∃ g : G, g ∈ T ∧ π g = y i from hcover i)).1

theorem liftTupleWithin_map (π : G →* B) (T : Subgroup G) {k : ℕ}
    (y : Fin k → B) (hcover : ∀ i, y i ∈ T.map π) (i : Fin k) :
    π (liftTupleWithin π T y hcover i) = y i :=
  (Classical.choose_spec
    (show ∃ g : G, g ∈ T ∧ π g = y i from hcover i)).2

/-- Actual lifts chosen inside T give an abelian layer of identical length. -/
noncomputable def pullbackLayerWithin (π : G →* B)
    (hπ : Function.Surjective π) (T : Subgroup G) (hT : T.Normal)
    {L K : Subgroup B} (layer : AbelianLayer L K) (hcover : K ≤ T.map π) :
    AbelianLayer (T ⊓ L.comap π) (T ⊓ K.comap π) := by
  let covers : ∀ i, layer.tuple i ∈ T.map π := fun i => hcover (layer.tuple_mem i)
  let x := liftTupleWithin π T layer.tuple covers
  have hxT : ∀ i, x i ∈ T := liftTupleWithin_mem π T layer.tuple covers
  have hxy : ∀ i, π (x i) = layer.tuple i := liftTupleWithin_map π T layer.tuple covers
  exact {
    lower_normal := normal_inf_explicit T (L.comap π) hT
      (normal_comap_explicit π L layer.lower_normal)
    upper_normal := normal_inf_explicit T (K.comap π) hT
      (normal_comap_explicit π K layer.upper_normal)
    lower_le_upper := fun g hg => ⟨hg.1, layer.lower_le_upper hg.2⟩
    length := layer.length
    tuple := x
    tuple_mem := fun i => ⟨hxT i, by
      change π (x i) ∈ K
      rw [hxy i]
      exact layer.tuple_mem i⟩
    commutator_mem := by
      intro a ha b hb
      refine ⟨T.mul_mem
        (T.mul_mem (T.mul_mem ha.1 hb.1) (T.inv_mem ha.1))
        (T.inv_mem hb.1), ?_⟩
      change π (a * b * a⁻¹ * b⁻¹) ∈ L
      simpa only [map_mul, map_inv] using
        layer.commutator_mem (π a) ha.2 (π b) hb.2
    generates := pullback_generation_within π hπ T hT L K
      layer.lower_le_upper hcover x layer.tuple hxT hxy layer.generates
  }

theorem pullbackLayerWithin_length (π : G →* B)
    (hπ : Function.Surjective π) (T : Subgroup G) (hT : T.Normal)
    {L K : Subgroup B} (layer : AbelianLayer L K) (hcover : K ≤ T.map π) :
    (pullbackLayerWithin π hπ T hT layer hcover).length = layer.length := by
  rfl

/-- The tuple-image assertion is stated with the length equality made explicit. -/
theorem pullbackLayerWithin_tuple_map (π : G →* B)
    (hπ : Function.Surjective π) (T : Subgroup G) (hT : T.Normal)
    {L K : Subgroup B} (layer : AbelianLayer L K) (hcover : K ≤ T.map π)
    (i : Fin layer.length) :
    π ((pullbackLayerWithin π hπ T hT layer hcover).tuple i) = layer.tuple i := by
  exact liftTupleWithin_map π T layer.tuple
    (fun j => hcover (layer.tuple_mem j)) i

/-- Pull back every finite layer inside T, preserving the exact total cost. -/
noncomputable def pullbackCertificateWithin (π : G →* B)
    (hπ : Function.Surjective π) (T : Subgroup G) (hT : T.Normal)
    {L K : Subgroup B} {c : ℕ} (cert : Certificate L K c)
    (hcover : K ≤ T.map π) :
    Certificate (T ⊓ L.comap π) (T ⊓ K.comap π) c := by
  classical
  revert hcover
  induction cert with
  | refl N hN =>
      intro hcover
      exact Certificate.refl _ (normal_inf_explicit T (N.comap π) hT
        (normal_comap_explicit π N hN))
  | step layer tail ih =>
      intro hcover
      exact Certificate.step (pullbackLayerWithin π hπ T hT layer hcover)
        (ih (layer.lower_le_upper.trans hcover))

/-- Ordinary surjective pullback is the T=top specialization. -/
noncomputable def pullbackCertificate (π : G →* B)
    (hπ : Function.Surjective π) {L K : Subgroup B} {c : ℕ}
    (cert : Certificate L K c) :
    Certificate (L.comap π) (K.comap π) c := by
  have htop : (⊤ : Subgroup G).Normal := {
    conj_mem := fun _ _ _ => by trivial
  }
  have hcover : K ≤ (⊤ : Subgroup G).map π := by
    intro b hb
    obtain ⟨g, rfl⟩ := hπ b
    exact ⟨g, by trivial, rfl⟩
  simpa only [top_inf_eq] using
    pullbackCertificateWithin π hπ ⊤ htop cert hcover

theorem comap_bot_eq_kernel (π : G →* B) :
    (⊥ : Subgroup B).comap π = π.ker := by
  ext g
  change (π g = 1) ↔ (π g = 1)
  rfl

theorem comap_top_eq_top (π : G →* B) :
    (⊤ : Subgroup B).comap π = ⊤ := by
  apply le_antisymm le_top
  intro g hg
  trivial

/-- A quotient certificate starts at the actual kernel after pullback. -/
noncomputable def certificateOfKernelAndQuotient (π : G →* B)
    (hπ : Function.Surjective π) {a b : ℕ}
    (kernel : Certificate (⊥ : Subgroup G) π.ker a)
    (quotient : Certificate (⊥ : Subgroup B) (⊤ : Subgroup B) b) :
    Certificate (⊥ : Subgroup G) (⊤ : Subgroup G) (b + a) := by
  have upper : Certificate π.ker (⊤ : Subgroup G) b := by
    simpa only [comap_bot_eq_kernel, comap_top_eq_top] using
      pullbackCertificate π hπ quotient
  exact Certificate.concat kernel upper

theorem generating_tuple_of_kernel_and_quotient_certificates (π : G →* B)
    (hπ : Function.Surjective π) {a b : ℕ}
    (kernel : Certificate (⊥ : Subgroup G) π.ker a)
    (quotient : Certificate (⊥ : Subgroup B) (⊤ : Subgroup B) b) :
    ∃ x : Fin (b + a) → G, Subgroup.closure (Set.range x) = ⊤ :=
  (certificateOfKernelAndQuotient π hπ kernel quotient).exists_generating_tuple

theorem rangeRestrict_kernel_eq (π : G →* B) :
    π.rangeRestrict.ker = π.ker := by
  ext g
  constructor
  · intro hg
    change π.rangeRestrict g = 1 at hg
    change π g = 1
    exact congrArg (fun z : π.range => (z : B)) hg
  · intro hg
    change π g = 1 at hg
    change π.rangeRestrict g = 1
    apply Subtype.ext
    exact hg

/-- The quotient group is the actual range, with no codomain surjectivity
assumption. The kernel certificate is still in the full source ambient group. -/
noncomputable def certificateOfKernelAndRange (π : G →* B) {a b : ℕ}
    (kernel : Certificate (⊥ : Subgroup G) π.ker a)
    (image : Certificate (⊥ : Subgroup π.range) (⊤ : Subgroup π.range) b) :
    Certificate (⊥ : Subgroup G) (⊤ : Subgroup G) (b + a) := by
  have hkernel : Certificate (⊥ : Subgroup G) π.rangeRestrict.ker a := by
    rw [rangeRestrict_kernel_eq]
    exact kernel
  exact certificateOfKernelAndQuotient π.rangeRestrict
    π.rangeRestrict_surjective hkernel image

theorem generating_tuple_of_kernel_and_range_certificates (π : G →* B)
    {a b : ℕ} (kernel : Certificate (⊥ : Subgroup G) π.ker a)
    (image : Certificate (⊥ : Subgroup π.range) (⊤ : Subgroup π.range) b) :
    ∃ x : Fin (b + a) → G, Subgroup.closure (Set.range x) = ⊤ :=
  (certificateOfKernelAndRange π kernel image).exists_generating_tuple

theorem inf_comap_map_self (π : G →* B) (T : Subgroup G) :
    T ⊓ (T.map π).comap π = T := by
  apply le_antisymm inf_le_left
  intro g hg
  exact ⟨hg, ⟨g, hg, rfl⟩⟩

theorem inf_comap_bot_of_injective_on (π : G →* B) (T : Subgroup G)
    (hinj : Function.Injective (fun g : T => π (g : G))) :
    T ⊓ (⊥ : Subgroup B).comap π = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  have hπg : π g = 1 := hg.2
  have heq : (⟨g, hg.1⟩ : T) = 1 := by
    apply hinj
    change π g = π (1 : G)
    rw [map_one]
    exact hπg
  change g = 1
  exact congrArg (fun z : T => (z : G)) heq

/-- An injective projection on a normal subgroup transports its image
certificate back into that subgroup, while retaining full ambient conjugation. -/
noncomputable def certificateOfInjectiveNormalImage (π : G →* B)
    (hπ : Function.Surjective π) (T : Subgroup G) (hT : T.Normal)
    (hinj : Function.Injective (fun g : T => π (g : G))) {c : ℕ}
    (image : Certificate (⊥ : Subgroup B) (T.map π) c) :
    Certificate (⊥ : Subgroup G) T c := by
  simpa only [inf_comap_bot_of_injective_on π T hinj, inf_comap_map_self] using
    pullbackCertificateWithin π hπ T hT image le_rfl

/-- Images of a layer retain the mapped actual tuple and its exact length. -/
def mapLayerSurjective (π : G →* B) (hπ : Function.Surjective π)
    {L K : Subgroup G} (layer : AbelianLayer L K) :
    AbelianLayer (L.map π) (K.map π) := {
  lower_normal := normal_map_explicit π hπ L layer.lower_normal
  upper_normal := normal_map_explicit π hπ K layer.upper_normal
  lower_le_upper := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, layer.lower_le_upper hg, rfl⟩
  length := layer.length
  tuple := fun i => π (layer.tuple i)
  tuple_mem := fun i => ⟨layer.tuple i, layer.tuple_mem i, rfl⟩
  commutator_mem := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨a * b * a⁻¹ * b⁻¹, layer.commutator_mem a ha b hb, ?_⟩
    simp only [map_mul, map_inv]
  generates := by
    have hmap : K.map π ≤ (L ⊔ Subgroup.closure
        (_root_.LargeOrbitResearch.conjugateRange layer.tuple)).map π := by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, layer.generates hg, rfl⟩
    rw [map_sup_explicit,
      map_closure_conjugates_explicit π hπ layer.tuple
        (fun i => π (layer.tuple i)) (fun i => rfl)] at hmap
    exact hmap
}

theorem mapLayerSurjective_length (π : G →* B) (hπ : Function.Surjective π)
    {L K : Subgroup G} (layer : AbelianLayer L K) :
    (mapLayerSurjective π hπ layer).length = layer.length := rfl

theorem mapLayerSurjective_tuple (π : G →* B) (hπ : Function.Surjective π)
    {L K : Subgroup G} (layer : AbelianLayer L K) (i : Fin layer.length) :
    (mapLayerSurjective π hπ layer).tuple i = π (layer.tuple i) := rfl

/-- Map every layer; collapsed factors are allowed, without changing the cost. -/
def mapCertificateSurjective (π : G →* B) (hπ : Function.Surjective π)
    {L K : Subgroup G} {c : ℕ} (cert : Certificate L K c) :
    Certificate (L.map π) (K.map π) c := by
  induction cert with
  | refl N hN =>
      exact Certificate.refl _ (normal_map_explicit π hπ N hN)
  | step layer tail ih =>
      exact Certificate.step (mapLayerSurjective π hπ layer) ih

/-- Restrict the codomain to the actual range before mapping a certificate. -/
def mapCertificateRange (π : G →* B) {L K : Subgroup G} {c : ℕ}
    (cert : Certificate L K c) :
    Certificate (L.map π.rangeRestrict) (K.map π.rangeRestrict) c :=
  mapCertificateSurjective π.rangeRestrict π.rangeRestrict_surjective cert

def mapLayerEquiv (e : G ≃* B) {L K : Subgroup G} (layer : AbelianLayer L K) :
    AbelianLayer (L.map e.toMonoidHom) (K.map e.toMonoidHom) :=
  mapLayerSurjective e.toMonoidHom e.surjective layer

/-- Equivalence transport maps the actual entries and preserves exact cost. -/
def mapCertificateEquiv (e : G ≃* B) {L K : Subgroup G} {c : ℕ}
    (cert : Certificate L K c) :
    Certificate (L.map e.toMonoidHom) (K.map e.toMonoidHom) c :=
  mapCertificateSurjective e.toMonoidHom e.surjective cert

end LargeOrbitTransport
