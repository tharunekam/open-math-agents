import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3

/-!
# Dense excess and the number of dense apex-radius pairs

UNCOMPILED until an exact-file hosted check and axiom reports are recorded.
The imported per-vertex estimate is from project commit
9022c04362ddea54f83818720ab39cf3251986c7, reduction R1.H3.R3,
Git blob c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3.

The color function is an explicit argument throughout. No hypothesis bounds
the number of dense radii at an apex. In particular this module does not use
the one-dense branch. Its new work is to make the set of dense radii exhaustive
and sum the existing per-vertex estimate over the original set X.
-/

open scoped EuclideanGeometry

namespace W08DensePairs

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- The original link class: two-subsets away from the apex whose completed
triangle has the specified color. -/
noncomputable def LinkClass (X : Finset α) (c : Finset α → ℝ)
    (a : α) (r : ℝ) : Finset (Finset α) :=
  ((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = r)

/-- Distinct colors of incident triangles with link class of size at least 13.
The image makes this a finite set; `mem_denseRadii_iff` proves it omits no
dense radius when the apex belongs to X. -/
noncomputable def DenseRadii (X : Finset α) (c : Finset α → ℝ)
    (a : α) : Finset ℝ :=
  (((X.powersetCard 3).filter (a ∈ ·)).image c).filter
    (fun r => 13 ≤ (LinkClass X c a r).card)

/-- Each distinct pair (apex, dense radius) is counted once, allowing any
number of different dense radii at an apex. -/
noncomputable def DensePairCount (X : Finset α) (c : Finset α → ℝ) : _root_.Nat :=
  ∑ a ∈ X, (DenseRadii X c a).card

/-- The exact color-based excess double sum from the pinned R3 reduction.
Subtraction is natural subtraction and occurs inside the triangle sum. -/
noncomputable def Excess (X : Finset α) (c : Finset α → ℝ) : _root_.Nat :=
  ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
    ((((X.powersetCard 3).filter (a ∈ ·)).filter
      (fun q => c q = c g)).card - 12)

private lemma insert_mem_incident (X : Finset α) {a : α} (ha : a ∈ X)
    {B : Finset α} (hB : B ∈ (X.erase a).powersetCard 2) :
    insert a B ∈ (X.powersetCard 3).filter (a ∈ ·) := by
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hB
  have outside : a ∉ B := fun h => notMem_erase a X (sub h)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self a B⟩
  · exact insert_subset ha (sub.trans (erase_subset a X))
  · rw [card_insert_of_notMem outside, size]

/-- There is no missing dense color outside the finite image. -/
theorem mem_denseRadii_iff (X : Finset α) (c : Finset α → ℝ)
    {a : α} (ha : a ∈ X) (r : ℝ) :
    r ∈ DenseRadii X c a ↔ 13 ≤ (LinkClass X c a r).card := by
  constructor
  · intro hr
    exact (mem_filter.mp hr).2
  · intro dense
    obtain ⟨B, hB⟩ := card_pos.mp (by omega : 0 < (LinkClass X c a r).card)
    obtain ⟨hB, color⟩ := mem_filter.mp hB
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨insert a B, insert_mem_incident X ha hB, color⟩, dense⟩

/-- Every color omitted from the chosen finite radius set is thin. -/
theorem linkClass_le_twelve_of_not_mem (X : Finset α) (c : Finset α → ℝ)
    {a : α} (ha : a ∈ X) (r : ℝ) (hr : r ∉ DenseRadii X c a) :
    (LinkClass X c a r).card ≤ 12 := by
  have not_dense : ¬ 13 ≤ (LinkClass X c a r).card :=
    fun h => hr ((mem_denseRadii_iff X c ha r).mpr h)
  omega

/-- Sum the original per-vertex estimate over all vertices, with no bound on
the number of dense radii at any one vertex. The fixed-edge cap is explicit. -/
theorem excess_le_densePairCount (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    Excess X c ≤ 864 * DensePairCount X c := by
  unfold Excess DensePairCount
  calc
    _ ≤ ∑ a ∈ X, 864 * (DenseRadii X c a).card := by
      apply sum_le_sum
      intro a ha
      exact _root_.OMA.DenseMany.ex_vertex_le X c hX edges ha
        (DenseRadii X c a)
        (fun r hr => linkClass_le_twelve_of_not_mem X c ha r hr)
    _ = _ := by rw [mul_sum]

/-- With the same explicitly supplied radius coloring, the link class is
exactly the original geometric radius class. General position is not an
extra hypothesis here: the realization equivalence is the needed input. -/
theorem linkClass_eq_geometric (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ,
      c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r)
    {a : ℝ²} (ha : a ∈ X) (r : ℝ) :
    LinkClass X c a r =
      ((X.erase a).powersetCard 2).filter
        (fun B => _root_.Erdos827.OnCircleOfRadius (insert a B) r) := by
  unfold LinkClass
  apply filter_congr
  intro B hB
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hB
  have outside : a ∉ B := fun h => notMem_erase a X (sub h)
  exact realizes (insert a B) (insert_subset ha (sub.trans (erase_subset a X)))
    (by rw [card_insert_of_notMem outside, size]) r

/-- This is the exact original geometric definition of a dense apex-radius
pair, expressed as membership in the finite set used by the global cap. -/
theorem mem_denseRadii_iff_geometric (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ,
      c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r)
    {a : ℝ²} (ha : a ∈ X) (r : ℝ) :
    r ∈ DenseRadii X c a ↔
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => _root_.Erdos827.OnCircleOfRadius (insert a B) r)).card := by
  rw [mem_denseRadii_iff X c ha r, linkClass_eq_geometric X c realizes ha r]

/-- The shared color-based EX is also exactly the geometric excess used in
the original reduction. The color is not re-chosen in this conversion. -/
theorem excess_eq_geometric (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ,
      c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    Excess X c =
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r : ℝ, _root_.Erdos827.OnCircleOfRadius T r ∧
            _root_.Erdos827.OnCircleOfRadius U r)).card - 12) := by
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      c U = c T ↔ ∃ r : ℝ, _root_.Erdos827.OnCircleOfRadius T r ∧
        _root_.Erdos827.OnCircleOfRadius U r := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · intro color
      exact ⟨c T, (realizes T tx t3 (c T)).mp rfl,
        (realizes U ux u3 (c T)).mp color⟩
    · rintro ⟨r, tr, ur⟩
      exact ((realizes U ux u3 r).mpr ur).trans ((realizes T tx t3 r).mpr tr).symm
  unfold Excess
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro T hT
  apply congrArg (fun n : _root_.Nat => n - 12)
  apply congrArg Finset.card
  ext U
  simp only [mem_filter]
  obtain ⟨hT3, _⟩ := mem_filter.mp hT
  constructor
  · rintro ⟨⟨hU, aU⟩, color⟩
    exact ⟨hU, aU, (same T hT3 U hU).mp color⟩
  · rintro ⟨hU, aU, radius⟩
    exact ⟨⟨hU, aU⟩, (same T hT3 U hU).mpr radius⟩

end W08DensePairs

/-! Independently expanded target guards. Finset transport is extensional,
so the guards do not assume that two synthesized predicate decisions are
definitionally identical. -/
namespace W08DensePairsGuards

open Finset
open scoped Classical

private theorem link_expansion {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) (a : α) (r : ℝ) :
    _root_.W08DensePairs.LinkClass X c a r =
      ((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = r) := by
  ext B
  simp only [_root_.W08DensePairs.LinkClass, mem_filter]

private theorem dense_expansion {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) (a : α) :
    _root_.W08DensePairs.DenseRadii X c a =
      (((X.powersetCard 3).filter (a ∈ ·)).image c).filter
        (fun r => 13 ≤ (((X.erase a).powersetCard 2).filter
          (fun B => c (insert a B) = r)).card) := by
  ext r
  simp only [_root_.W08DensePairs.DenseRadii, mem_filter, mem_image]
  rw [link_expansion X c a r]

theorem dense_membership_exact {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) {a : α} (ha : a ∈ X) (r : ℝ) :
    r ∈ (((X.powersetCard 3).filter (a ∈ ·)).image c).filter
      (fun s => 13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => c (insert a B) = s)).card) ↔
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => c (insert a B) = r)).card := by
  have candidate := _root_.W08DensePairs.mem_denseRadii_iff X c ha r
  rw [dense_expansion X c a, link_expansion X c a r] at candidate
  exact candidate

theorem omitted_class_exact {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) {a : α} (ha : a ∈ X) (r : ℝ)
    (omitted : r ∉ (((X.powersetCard 3).filter (a ∈ ·)).image c).filter
      (fun s => 13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => c (insert a B) = s)).card)) :
    (((X.erase a).powersetCard 2).filter
      (fun B => c (insert a B) = r)).card ≤ 12 := by
  have named_omitted : r ∉ _root_.W08DensePairs.DenseRadii X c a := by
    rw [dense_expansion X c a]
    exact omitted
  have candidate := _root_.W08DensePairs.linkClass_le_twelve_of_not_mem
    X c ha r named_omitted
  rw [link_expansion X c a r] at candidate
  exact candidate

theorem excess_cap_exact {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    (∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      ((((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun q => c q = c g)).card - 12)) ≤
      864 * (∑ a ∈ X,
        ((((X.powersetCard 3).filter (a ∈ ·)).image c).filter
          (fun r => 13 ≤ (((X.erase a).powersetCard 2).filter
            (fun B => c (insert a B) = r)).card)).card) := by
  have count_eq : _root_.W08DensePairs.DensePairCount X c =
      ∑ a ∈ X, ((((X.powersetCard 3).filter (a ∈ ·)).image c).filter
        (fun r => 13 ≤ (((X.erase a).powersetCard 2).filter
          (fun B => c (insert a B) = r)).card)).card := by
    unfold _root_.W08DensePairs.DensePairCount
    apply sum_congr rfl
    intro a _
    exact congrArg Finset.card (dense_expansion X c a)
  have excess_eq : _root_.W08DensePairs.Excess X c =
      ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun q => c q = c g)).card - 12) := by
    unfold _root_.W08DensePairs.Excess
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro g _
    apply congrArg (fun n : _root_.Nat => n - 12)
    apply congrArg Finset.card
    ext q
    simp only [mem_filter]
  have candidate := _root_.W08DensePairs.excess_le_densePairCount X c hX edges
  rw [excess_eq, count_eq] at candidate
  exact candidate

theorem geometric_membership_exact (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ,
      c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r)
    {a : ℝ²} (ha : a ∈ X) (r : ℝ) :
    r ∈ (((X.powersetCard 3).filter (a ∈ ·)).image c).filter
      (fun s => 13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => c (insert a B) = s)).card) ↔
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => _root_.Erdos827.OnCircleOfRadius (insert a B) r)).card := by
  have candidate := _root_.W08DensePairs.mem_denseRadii_iff_geometric X c realizes ha r
  rw [dense_expansion X c a] at candidate
  exact candidate

theorem geometric_excess_exact (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ,
      c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    (∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      ((((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun q => c q = c g)).card - 12)) =
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r : ℝ, _root_.Erdos827.OnCircleOfRadius T r ∧
            _root_.Erdos827.OnCircleOfRadius U r)).card - 12) :=
  _root_.W08DensePairs.excess_eq_geometric X c realizes

end W08DensePairsGuards

#print axioms _root_.OMA.DenseMany.ex_vertex_le
#print axioms _root_.W08DensePairs.mem_denseRadii_iff
#print axioms _root_.W08DensePairs.linkClass_le_twelve_of_not_mem
#print axioms _root_.W08DensePairs.excess_le_densePairCount
#print axioms _root_.W08DensePairs.linkClass_eq_geometric
#print axioms _root_.W08DensePairs.mem_denseRadii_iff_geometric
#print axioms _root_.W08DensePairs.excess_eq_geometric
#print axioms _root_.W08DensePairsGuards.dense_membership_exact
#print axioms _root_.W08DensePairsGuards.omitted_class_exact
#print axioms _root_.W08DensePairsGuards.excess_cap_exact
#print axioms _root_.W08DensePairsGuards.geometric_membership_exact
#print axioms _root_.W08DensePairsGuards.geometric_excess_exact
