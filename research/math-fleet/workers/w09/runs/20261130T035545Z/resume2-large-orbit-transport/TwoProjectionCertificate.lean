import Mathlib

/-!
A small ordinary-generation bridge for the large-orbit research route.

This is an uncompiled source candidate, with no target solution declaration.
It exposes product decomposition and commutator membership directly.  In the
intended application they follow from normality, H K = G, and an abelian factor.
No finite-group rank or normal-generator count is substituted for a tuple.
-/

namespace LargeOrbitResearch

universe u v
variable {G : Type u} [Group G] {ι : Type v}

/-- All conjugates in the ambient group of members of a specified family. -/
def conjugateRange (x : ι → G) : Set G :=
  {y | ∃ g : G, ∃ i : ι, y = g * x i * g⁻¹}

/-- A subgroup containing H, L, and X contains every G-conjugate of X when
G = H K and the relevant K-commutators lie in L. -/
theorem conjugateRange_subset_of_commutator
    (L K H J : Subgroup G) (x : ι → G)
    (hHJ : H ≤ J) (hLJ : L ≤ J)
    (hxK : ∀ i, x i ∈ K) (hxJ : ∀ i, x i ∈ J)
    (hcomm : ∀ a : G, a ∈ K → ∀ b : G, b ∈ K →
      a * b * a⁻¹ * b⁻¹ ∈ L)
    (hcover : ∀ g : G, ∃ h : G, h ∈ H ∧
      ∃ k : G, k ∈ K ∧ g = h * k) :
    conjugateRange x ⊆ J := by
  rintro y ⟨g, i, rfl⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := hcover g
  have hc : k * x i * k⁻¹ * (x i)⁻¹ ∈ J :=
    hLJ (hcomm k hk (x i) (hxK i))
  have hkx : k * x i * k⁻¹ ∈ J := by
    have hm := J.mul_mem hc (hxJ i)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm
  have hm : h * (k * x i * k⁻¹) * h⁻¹ ∈ J :=
    J.mul_mem (J.mul_mem (hHJ hh) hkx) (J.inv_mem (hHJ hh))
  simpa only [mul_inv_rev, mul_assoc] using hm

/-- The one-step augmentation lemma: ordinary adjunction of X to a supplement
of K generates the full group modulo L.  Normality is not hidden in a rank
invariant; its two concrete consequences are explicit hypotheses. -/
theorem abelian_layer_augmentation
    (L K H : Subgroup G) (x : ι → G)
    (hxK : ∀ i, x i ∈ K)
    (hcomm : ∀ a : G, a ∈ K → ∀ b : G, b ∈ K →
      a * b * a⁻¹ * b⁻¹ ∈ L)
    (hcover : ∀ g : G, ∃ h : G, h ∈ H ∧
      ∃ k : G, k ∈ K ∧ g = h * k)
    (hgen : K ≤ L ⊔ Subgroup.closure (conjugateRange x)) :
    (H ⊔ Subgroup.closure (Set.range x)) ⊔ L = ⊤ := by
  let J : Subgroup G := (H ⊔ Subgroup.closure (Set.range x)) ⊔ L
  have hHJ : H ≤ J :=
    (le_sup_left : H ≤ H ⊔ Subgroup.closure (Set.range x)).trans le_sup_left
  have hLJ : L ≤ J := le_sup_right
  have hXJ : Subgroup.closure (Set.range x) ≤ J :=
    (le_sup_right : Subgroup.closure (Set.range x) ≤
      H ⊔ Subgroup.closure (Set.range x)).trans le_sup_left
  have hconj : Subgroup.closure (conjugateRange x) ≤ J := by
    apply Subgroup.closure_le.mpr
    exact conjugateRange_subset_of_commutator L K H J x hHJ hLJ hxK
      (fun i => hXJ (Subgroup.subset_closure ⟨i, rfl⟩)) hcomm hcover
  have hKJ : K ≤ J := hgen.trans (sup_le hLJ hconj)
  change J = ⊤
  apply le_antisymm le_top
  intro g _
  obtain ⟨h, hh, k, hk, rfl⟩ := hcover g
  exact J.mul_mem (hHJ hh) (hKJ hk)

end LargeOrbitResearch

/-!
Explicit normal-series certificates and ordinary finite tuples.

This extension is an uncompiled source candidate.  It preserves the reviewed
one-layer proof verbatim in the standalone bundle.  Each layer stores an actual
tuple and its natural length.  The certificate cost is their sum.
-/

namespace LargeOrbitSeries

universe u
variable {G : Type u} [Group G]

/-- Membership in a join with a normal right factor has an actual product
factorization.  The product subgroup is constructed explicitly. -/
theorem factorization_of_mem_sup_of_normal
    (H K : Subgroup G) (hK : K.Normal) {g : G} (hg : g ∈ H ⊔ K) :
    ∃ h : G, h ∈ H ∧ ∃ k : G, k ∈ K ∧ g = h * k := by
  let P : Subgroup G := {
    carrier := {g | ∃ h : G, h ∈ H ∧ ∃ k : G, k ∈ K ∧ g = h * k}
    one_mem' := ⟨1, H.one_mem, 1, K.one_mem, by simp⟩
    mul_mem' := by
      rintro a b ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
      refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂,
        (h₂⁻¹ * k₁ * h₂) * k₂, ?_, ?_⟩
      · apply K.mul_mem _ hk₂
        simpa only [inv_inv] using hK.conj_mem k₁ hk₁ h₂⁻¹
      · group
    inv_mem' := by
      rintro a ⟨h, hh, k, hk, rfl⟩
      refine ⟨h⁻¹, H.inv_mem hh, h * k⁻¹ * h⁻¹,
        hK.conj_mem k⁻¹ (K.inv_mem hk) h, ?_⟩
      group
  }
  have hHP : H ≤ P := by
    intro h hh
    exact ⟨h, hh, 1, K.one_mem, by simp⟩
  have hKP : K ≤ P := by
    intro k hk
    exact ⟨1, H.one_mem, k, hk, by simp⟩
  exact (sup_le hHP hKP) hg

/-- A normal-factor supplement supplies the factorization required by the
reviewed one-layer augmentation lemma. -/
theorem factorization_of_sup_eq_top
    (H K : Subgroup G) (hK : K.Normal) (hcover : H ⊔ K = ⊤) :
    ∀ g : G, ∃ h : G, h ∈ H ∧ ∃ k : G, k ∈ K ∧ g = h * k := by
  intro g
  apply factorization_of_mem_sup_of_normal H K hK
  rw [hcover]
  trivial

/-- Explicit product coverage also implies join coverage without normality. -/
theorem sup_eq_top_of_factorization
    (H K : Subgroup G)
    (hcover : ∀ g : G, ∃ h : G, h ∈ H ∧
      ∃ k : G, k ∈ K ∧ g = h * k) :
    H ⊔ K = ⊤ := by
  apply le_antisymm le_top
  intro g _
  obtain ⟨h, hh, k, hk, rfl⟩ := hcover g
  exact (H ⊔ K).mul_mem (le_sup_left hh) (le_sup_right hk)

/-- Normality and a join supplement can replace the explicit product
hypothesis of the one-layer result. -/
theorem abelian_layer_augmentation_of_normal
    (L K H : Subgroup G) (k : ℕ) (x : Fin k → G)
    (hK : K.Normal) (hcover : H ⊔ K = ⊤)
    (hxK : ∀ i, x i ∈ K)
    (hcomm : ∀ a : G, a ∈ K → ∀ b : G, b ∈ K →
      a * b * a⁻¹ * b⁻¹ ∈ L)
    (hgen : K ≤ L ⊔ Subgroup.closure
      (_root_.LargeOrbitResearch.conjugateRange x)) :
    (H ⊔ Subgroup.closure (Set.range x)) ⊔ L = ⊤ := by
  exact _root_.LargeOrbitResearch.abelian_layer_augmentation L K H x hxK
    hcomm (factorization_of_sup_eq_top H K hK hcover) hgen

/-- Append two actual tuples, preserving the exact sum of their lengths. -/
def append {a b : ℕ} (x : Fin a → G) (y : Fin b → G) : Fin (a + b) → G :=
  fun i => if hi : i.1 < a then x ⟨i.1, hi⟩ else y ⟨i.1 - a, by omega⟩

theorem append_left {a b : ℕ} (x : Fin a → G) (y : Fin b → G) (i : Fin a) :
    append x y ⟨i.1, by omega⟩ = x i := by
  simp [append, i.2]

theorem append_right {a b : ℕ} (x : Fin a → G) (y : Fin b → G) (i : Fin b) :
    append x y ⟨a + i.1, by omega⟩ = y i := by
  have hnot : ¬ a + i.1 < a := by omega
  simp [append, hnot]

/-- Concatenation gives precisely the join of the two tuple closures. -/
theorem closure_append {a b : ℕ} (x : Fin a → G) (y : Fin b → G) :
    Subgroup.closure (Set.range (append x y)) =
      Subgroup.closure (Set.range x) ⊔ Subgroup.closure (Set.range y) := by
  apply le_antisymm
  · apply Subgroup.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    dsimp only [append]
    split_ifs with hi
    · exact le_sup_left (Subgroup.subset_closure ⟨⟨i.1, hi⟩, rfl⟩)
    · exact le_sup_right (Subgroup.subset_closure ⟨⟨i.1 - a, by omega⟩, rfl⟩)
  · apply sup_le
    · apply Subgroup.closure_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure ⟨⟨i.1, by omega⟩, append_left x y i⟩
    · apply Subgroup.closure_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure ⟨⟨a + i.1, by omega⟩, append_right x y i⟩

/-- The empty tuple has bottom closure, including for nontrivial groups. -/
theorem closure_empty_tuple :
    Subgroup.closure (Set.range (Fin.elim0 : Fin 0 → G)) = ⊥ := by
  apply le_antisymm
  · apply Subgroup.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Fin.elim0 i
  · exact bot_le

/-- Concrete data for an abelian normal layer, including its chosen tuple.
The generation field is a closure assertion modulo the lower subgroup.
No group-rank bound is assumed. -/
structure AbelianLayer (L K : Subgroup G) where
  lower_normal : L.Normal
  upper_normal : K.Normal
  lower_le_upper : L ≤ K
  length : ℕ
  tuple : Fin length → G
  tuple_mem : ∀ i, tuple i ∈ K
  commutator_mem : ∀ a : G, a ∈ K → ∀ b : G, b ∈ K →
    a * b * a⁻¹ * b⁻¹ ∈ L
  generates : K ≤ L ⊔ Subgroup.closure
    (_root_.LargeOrbitResearch.conjugateRange tuple)

/-- The stored layer tuple augments any supplement, modulo the lower term. -/
theorem AbelianLayer.augment {L K : Subgroup G} (layer : AbelianLayer L K)
    (H : Subgroup G) (hcover : H ⊔ K = ⊤) :
    (H ⊔ Subgroup.closure (Set.range layer.tuple)) ⊔ L = ⊤ := by
  exact abelian_layer_augmentation_of_normal L K H layer.length layer.tuple
    layer.upper_normal hcover layer.tuple_mem layer.commutator_mem layer.generates

/-- A finite normal series with explicit layer tuples and their total cost.
The constructor stores the top layer first, so tuple lengths add in that order.
A reflexive certificate has no layers and cost zero. -/
inductive Certificate : Subgroup G → Subgroup G → ℕ → Type u
  | refl (N : Subgroup G) (hN : N.Normal) : Certificate N N 0
  | step {L M K : Subgroup G} {c : ℕ}
      (layer : AbelianLayer M K) (tail : Certificate L M c) :
      Certificate L K (layer.length + c)

/-- The endpoints of a certificate are ordered as recorded by its layers. -/
theorem Certificate.lower_le_upper {L K : Subgroup G} {c : ℕ}
    (cert : Certificate L K c) : L ≤ K := by
  induction cert with
  | refl N hN => exact le_rfl
  | step layer tail ih => exact ih.trans layer.lower_le_upper

/-- Every lower endpoint is normal in the ambient group, even for an empty
certificate. -/
theorem Certificate.lower_normal {L K : Subgroup G} {c : ℕ}
    (cert : Certificate L K c) : L.Normal := by
  induction cert with
  | refl N hN => exact hN
  | step layer tail ih => exact ih

/-- Every upper endpoint is normal in the ambient group. -/
theorem Certificate.upper_normal {L K : Subgroup G} {c : ℕ}
    (cert : Certificate L K c) : K.Normal := by
  cases cert with
  | refl N hN => exact hN
  | step layer tail => exact layer.upper_normal

/-- Concatenate adjacent certificates.  Its cost is exactly the sum of the
upper certificate's cost and the lower certificate's cost. -/
def Certificate.concat {L M K : Subgroup G} {a b : ℕ}
    (lower : Certificate L M a) (upper : Certificate M K b) :
    Certificate L K (b + a) := by
  induction upper with
  | refl N hN =>
      simpa only [Nat.zero_add] using lower
  | step layer tail ih =>
      simpa only [Nat.add_assoc] using Certificate.step layer ih

/-- Iterate the actual layer tuples down the series.  This is augmentation of
an ambient-group supplement, not ordinary generation of every normal term. -/
theorem Certificate.augment {L K : Subgroup G} {c : ℕ}
    (cert : Certificate L K c) (H : Subgroup G) (hcover : H ⊔ K = ⊤) :
    ∃ x : Fin c → G, (H ⊔ Subgroup.closure (Set.range x)) ⊔ L = ⊤ := by
  induction cert generalizing H with
  | refl N hN =>
      refine ⟨Fin.elim0, ?_⟩
      simpa only [closure_empty_tuple, sup_bot_eq] using hcover
  | step layer tail ih =>
      have hnext := layer.augment H hcover
      obtain ⟨y, hy⟩ := ih (H ⊔ Subgroup.closure (Set.range layer.tuple)) hnext
      refine ⟨append layer.tuple y, ?_⟩
      rw [closure_append]
      simpa only [sup_assoc] using hy

/-- A certificate down to the trivial subgroup gives ordinary augmentation. -/
theorem Certificate.augment_from_bot {K : Subgroup G} {c : ℕ}
    (cert : Certificate (⊥ : Subgroup G) K c)
    (H : Subgroup G) (hcover : H ⊔ K = ⊤) :
    ∃ x : Fin c → G, H ⊔ Subgroup.closure (Set.range x) = ⊤ := by
  obtain ⟨x, hx⟩ := cert.augment H hcover
  exact ⟨x, by simpa only [sup_bot_eq] using hx⟩

/-- A full bottom-to-top certificate gives an ordinary tuple of exactly the
recorded cost.  There is no finiteness or solubility hypothesis hidden here. -/
theorem Certificate.exists_generating_tuple {c : ℕ}
    (cert : Certificate (⊥ : Subgroup G) (⊤ : Subgroup G) c) :
    ∃ x : Fin c → G, Subgroup.closure (Set.range x) = ⊤ := by
  obtain ⟨x, hx⟩ := cert.augment_from_bot ⊥ (by simp)
  exact ⟨x, by simpa only [bot_sup_eq] using hx⟩

section Kernel

variable {B : Type*} [Group B]

/-- If H covers the actual image of a homomorphism, every element factors as
an element of H followed by an element of its kernel. -/
theorem kernel_factorization_of_range_le_map
    (π : G →* B) (H : Subgroup G) (himage : π.range ≤ H.map π) :
    ∀ g : G, ∃ h : G, h ∈ H ∧ ∃ k : G, k ∈ π.ker ∧ g = h * k := by
  intro g
  obtain ⟨h, hh, heq⟩ := himage (show π g ∈ π.range from ⟨g, rfl⟩)
  refine ⟨h, hh, h⁻¹ * g, ?_, ?_⟩
  · change π (h⁻¹ * g) = 1
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  · group

/-- A kernel certificate and an already lifted ordinary generating tuple for
the image combine into an ordinary tuple, with the exact sum of lengths. -/
theorem generating_tuple_of_kernel_certificate_and_projected_tuple
    (π : G →* B) {c m : ℕ}
    (cert : Certificate (⊥ : Subgroup G) π.ker c) (y : Fin m → G)
    (hy : Subgroup.closure (Set.range (fun i => π (y i))) = π.range) :
    ∃ z : Fin (m + c) → G, Subgroup.closure (Set.range z) = ⊤ := by
  let H : Subgroup G := Subgroup.closure (Set.range y)
  have himage : π.range ≤ H.map π := by
    rw [← hy]
    apply Subgroup.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
  have hcover : H ⊔ π.ker = ⊤ :=
    sup_eq_top_of_factorization H π.ker
      (kernel_factorization_of_range_le_map π H himage)
  obtain ⟨x, hx⟩ := cert.augment_from_bot H hcover
  refine ⟨append y x, ?_⟩
  rw [closure_append]
  exact hx

/-- Image elements are lifted explicitly; the hypothesis concerns the actual
range, so the codomain need not be the whole image or a finite group. -/
theorem generating_tuple_of_kernel_certificate_and_image_tuple
    (π : G →* B) {c m : ℕ}
    (cert : Certificate (⊥ : Subgroup G) π.ker c) (y : Fin m → B)
    (hy : Subgroup.closure (Set.range y) = π.range) :
    ∃ z : Fin (m + c) → G, Subgroup.closure (Set.range z) = ⊤ := by
  classical
  have hlift : ∀ i, ∃ g : G, π g = y i := by
    intro i
    have hi : y i ∈ π.range := by
      rw [← hy]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    exact hi
  choose x hx using hlift
  have hfun : (fun i => π (x i)) = y := funext hx
  apply generating_tuple_of_kernel_certificate_and_projected_tuple π cert x
  rw [hfun, hy]

end Kernel

end LargeOrbitSeries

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
