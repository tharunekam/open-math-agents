import Mathlib

/-!
# A coefficient-12 refinement of the existing Erdos827 tri_bound

Development status: UNCOMPILED until an exact-file hosted Lean check is recorded.
This is an isolated complementary helper, not a catalogue proof or target claim.

Source provenance:
* Repository: tharunekam/open-math-agents
* Worker/source commit: 9022c04362ddea54f83818720ab39cf3251986c7
* Source path: reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean
* Source Git blob: c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3
* Reused declarations: OMA.DenseMany.edge_fiber, two_faces, tri_bound.

Original source credits are retained:
Credit: @bnb9001.
Reused code: fixed-chord bound and radius coloring by @ivillar (#4882) and
@Genbox (#1550); shadow budget and link counting by Marcus Buffett (#4926)
and @lettucrisp (#25886).

The two private helper proofs below reproduce the pinned source. The tri_bound
witness construction is preserved. Its covering blocks retain the predicate
"a belongs to T", giving 12 incident flags per four-set instead of all 16 pairs.
Only the numerical coefficient changes in the exported statement.
See W08TriBound12-notes.md for the proof delta and integration boundary.
-/

namespace W08RecoveryTriBound12

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]


private lemma edge_fiber (X B : Finset α) (c : Finset α → ℝ) (r : ℝ) (sb : B.card=2)
    (cap : ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((X.powersetCard 3).filter (B ⊆ ·)).filter (fun T => c T=r)).card ≤ 2 := by
  let S := ((X.powersetCard 3).filter (B ⊆ ·)).filter fun T => c T=r
  let Z := (X\B).filter fun z => c (insert z B)=r
  have sub : S ⊆ Z.image (fun z => insert z B) := by
    intro T h
    obtain ⟨hT,col⟩ := mem_filter.mp h
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨tx,st⟩ := mem_powersetCard.mp hT
    have cs : (T\B).card=1 := by rw [card_sdiff_of_subset contains,st,sb]
    obtain ⟨z,hz⟩ := card_eq_one.mp cs
    have inD : z∈T\B := by rw [hz]; simp
    have eq : insert z B=T := by
      rw [←singleton_union,←hz,sdiff_union_of_subset contains]
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨tx (mem_sdiff.mp inD).1,(mem_sdiff.mp inD).2⟩,eq ▸ col⟩,eq⟩
  exact (card_le_card sub).trans (card_image_le.trans cap)

private lemma two_faces {Q p q : Finset α} (hQ : Q.card = 4) (hp : p ⊆ Q) (hq : q ⊆ Q)
    (p3 : p.card = 3) (q3 : q.card = 3) (ne : p ≠ q) : (p ∩ q).card = 2 ∧ p ∪ q = Q := by
  have u := card_union_add_card_inter p q
  have le4 := card_le_card (union_subset hp hq)
  have lt3 : (p ∩ q).card ≠ 3 := by
    intro h
    have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
    have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
    exact ne (e1.symm.trans e2)
  have le3 : (p ∩ q).card ≤ 3 := p3 ▸ card_le_card inter_subset_left
  refine ⟨by omega, eq_of_subset_of_card_le (union_subset hp hq) (by omega)⟩

/-- The incident vertex--triangle flags of a four-element set number exactly twelve. -/
theorem four_set_incidence_card (Q : Finset α) (hQ : Q.card = 4) :
    ((Q ×ˢ Q.powersetCard 3).filter (fun x => x.1 ∈ x.2)).card = 12 := by
  calc
    ((Q ×ˢ Q.powersetCard 3).filter (fun x => x.1 ∈ x.2)).card =
        ∑ T ∈ Q.powersetCard 3, (Q.filter (fun a => a ∈ T)).card := by
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
      simp only [Finset.card_filter]
    _ = ∑ T ∈ Q.powersetCard 3, 3 := by
      apply Finset.sum_congr rfl
      intro T hT
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
      have hfilter : Q.filter (fun a => a ∈ T) = T := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hfilter, hcard]
    _ = 12 := by
      rw [Finset.sum_const, Finset.card_powersetCard, hQ]
      norm_num

/-- The original tri_bound, with its edge-fiber hypothesis and full predicate unchanged,
    sharpened from coefficient sixteen to coefficient twelve. -/
theorem tri_bound12 (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    ((X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤ 12 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
  have sub : (X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)) ⊆ (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).biUnion (fun Q => (Q ×ˢ Q.powersetCard 3).filter (fun y => y.1 ∈ y.2)) := by
    intro x hx
    obtain ⟨hx, ag, two, ng⟩ := mem_filter.mp hx
    obtain ⟨-, hg⟩ := mem_product.mp hx
    obtain ⟨gx, g3⟩ := mem_powersetCard.mp hg
    obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp (show 1 < (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card by omega)
    have pqi : (p ∩ q).card = 2 := by
      by_contra h; exact ng ⟨p, hp, q, hq, pq, h⟩
    obtain ⟨hpG, adp⟩ := mem_filter.mp hp
    obtain ⟨hqG, adq⟩ := mem_filter.mp hq
    obtain ⟨hp3, -⟩ := mem_filter.mp hpG
    obtain ⟨hq3, -⟩ := mem_filter.mp hqG
    obtain ⟨px, p3⟩ := mem_powersetCard.mp hp3
    obtain ⟨qx, q3⟩ := mem_powersetCard.mp hq3
    obtain ⟨-, -, gp, cgp, igp⟩ := adp
    obtain ⟨-, -, gq, cgq, igq⟩ := adq
    -- q lies in g ∪ p
    have qsub : q ⊆ x.2 ∪ p := by
      by_contra hn
      have lt : (q ∩ (x.2 ∪ p)).card < 3 := by
        by_contra h
        have e := eq_of_subset_of_card_le (inter_subset_left : q ∩ (x.2 ∪ p) ⊆ q)
          (by omega : q.card ≤ (q ∩ (x.2 ∪ p)).card)
        exact hn (by rw [← e]; exact inter_subset_right)
      rw [inter_union_distrib_left] at lt
      have u := card_union_add_card_inter (q ∩ x.2) (q ∩ p)
      rw [inter_comm q x.2, inter_comm q p] at u lt
      have e : (x.2 ∩ q) ∩ (p ∩ q) = x.2 ∩ p := eq_of_subset_of_card_le
        (fun z hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1,
          (mem_inter.mp (mem_inter.mp hz).2).1⟩) (by omega)
      have Bq : x.2 ∩ p ⊆ q := fun z hz => by
        rw [← e] at hz; exact (mem_inter.mp (mem_inter.mp hz).1).2
      have BX : x.2 ∩ p ⊆ X := inter_subset_left.trans gx
      have fib := edge_fiber X (x.2 ∩ p) c (c x.2) igp (edges _ BX igp _)
      have three : ({x.2, p, q} : Finset (Finset α)) ⊆
          ((X.powersetCard 3).filter ((x.2 ∩ p) ⊆ ·)).filter (fun T => c T = c x.2) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg, inter_subset_left⟩, rfl⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp3, inter_subset_right⟩, cgp.symm⟩
        · rw [mem_singleton.mp hz]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq3, Bq⟩, cgq.symm⟩
      have c3 : ({x.2, p, q} : Finset (Finset α)).card = 3 :=
        card_eq_three.mpr ⟨_, _, _, gp, gq, pq, rfl⟩
      have := card_le_card three
      omega
    have Q4 : (x.2 ∪ p).card = 4 := by have := card_union_add_card_inter x.2 p; omega
    set Q := x.2 ∪ p with hQ
    have QX : Q ⊆ X := union_subset gx px
    have facts : ∀ u ∈ ({x.2, p, q} : Finset (Finset α)),
        u ∈ X.powersetCard 3 ∧ u ⊆ Q ∧ c u = c x.2 := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hg, subset_union_left, rfl⟩
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hp3, subset_union_right, cgp.symm⟩
      · rw [mem_singleton.mp hu]; exact ⟨hq3, qsub, cgq.symm⟩
    have off : ({x.2, p, q} : Finset (Finset α)).offDiag ⊆
        (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun y => y.1 ∪ y.2 = Q) := by
      intro y hy
      obtain ⟨h1, h2, ne⟩ := mem_offDiag.mp hy
      obtain ⟨u3, uQ, cu⟩ := facts _ h1
      obtain ⟨v3, vQ, cv⟩ := facts _ h2
      obtain ⟨int, un⟩ := two_faces Q4 uQ vQ (mem_powersetCard.mp u3).2
        (mem_powersetCard.mp v3).2 ne
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨u3, v3⟩, Ne.symm ne,
        cv.trans cu.symm, int⟩, un⟩
    have c3 : ({x.2, p, q} : Finset (Finset α)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, gp, gq, pq, rfl⟩
    have six := card_le_card off
    rw [offDiag_card, c3] at six
    refine mem_biUnion.mpr ⟨Q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨QX, Q4⟩, by omega⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨subset_union_left ag, mem_powersetCard.mpr ⟨subset_union_left, g3⟩⟩, ag⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ Q ∈ ((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card)), 12 := sum_le_sum (fun Q hQ => by
          have q4 := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
          exact (four_set_incidence_card Q q4).le)
    _ = 12 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by rw [sum_const, smul_eq_mul, mul_comm]
end W08RecoveryTriBound12

-- Explicit full statements with root-qualified proof terms. These checks do not
-- use a local alias or infer the expected statement from the candidate theorem.
namespace W08RecoveryTriBound12Guards

open Finset
open scoped Classical

theorem incidence_statement {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 4) :
    ((Q ×ˢ Q.powersetCard 3).filter (fun x => x.1 ∈ x.2)).card = 12 :=
  _root_.W08RecoveryTriBound12.four_set_incidence_card Q hQ

theorem exact_statement {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    ((X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤ 12 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card :=
  _root_.W08RecoveryTriBound12.tri_bound12 X c edges

end W08RecoveryTriBound12Guards

#print axioms _root_.W08RecoveryTriBound12.four_set_incidence_card
#print axioms _root_.W08RecoveryTriBound12.tri_bound12
#print axioms _root_.W08RecoveryTriBound12Guards.incidence_statement
#print axioms _root_.W08RecoveryTriBound12Guards.exact_statement
