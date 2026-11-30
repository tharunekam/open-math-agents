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
