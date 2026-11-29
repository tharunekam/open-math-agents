import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2

/-!
Research helper draft only. Not kernel checked; not an exact target solution.
The witness predicate is the exact one in the parent reduction, with the witness
made explicit. These are ingredients for the aggregate row bound in ROW_OVERLAP.md.
-/

namespace OMA.Research.W05
open EuclideanGeometry
open scoped Classical BigOperators
noncomputable section

open OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2

def W (S : Finset ℝ²) (u v : ℝ² × ℝ²) (z : ℝ²) : Prop :=
  z ∈ S ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧
    z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
    z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]

theorem witness_unique {S : Finset ℝ²} {u v : ℝ² × ℝ²} {z w : ℝ²}
    (hz : W S u v z) (hw : W S u v w) : z = w := by
  rcases hz with ⟨_, _, _, _, _, _, _, hne, hz1, hz2⟩
  rcases hw with ⟨_, _, _, _, _, _, _, _, hw1, hw2⟩
  exact unique_inter_of_ne_lines hne hz1 hz2 hw1 hw2

private theorem four_card {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²))
    {a b p q r t : ℝ²}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (ht : t ∈ S)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t)
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    (hpl : p ∈ line[ℝ, a, b]) (hql : q ∈ line[ℝ, a, b])
    (hrl : r ∈ line[ℝ, a, b]) (htl : t ∈ line[ℝ, a, b]) :
    (S.filter (fun v => v ∈ line[ℝ, a, b])).card = 4 := by
  classical
  apply le_antisymm (line_card_le_four hcap a b)
  let T : Finset ℝ² := {p, q, r, t}
  have hT : T.card = 4 := by
    simp [T, hpq, hpr, hpt, hqr, hqt, hrt]
  have hsub : T ⊆ S.filter (fun v => v ∈ line[ℝ, a, b]) := by
    intro v hv
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hp, hpl⟩
    · exact Finset.mem_filter.mpr ⟨hq, hql⟩
    · exact Finset.mem_filter.mpr ⟨hr, hrl⟩
    · exact Finset.mem_filter.mpr ⟨ht, htl⟩
  have hc := Finset.card_le_card hsub
  omega

/-- Equal-witness records force a four-rich line through b,c. -/
theorem equal_witness_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²))
    {a b c x y z : ℝ²} (hb : b ∈ S) (hc : c ∈ S) (hy : y ∈ S) (hbc : b ≠ c)
    (hz : W S (x,y) (a,b) z) (hw : W S (x,y) (a,c) z) :
    (S.filter (fun v => v ∈ line[ℝ, b, c])).card = 4 := by
  rcases hz with ⟨hzS, _, hyb, _, _, hzy, hzb, _, _, hzby⟩
  rcases hw with ⟨_, _, hyc, _, _, _, hzc, _, _, hzcy⟩
  have e1 : line[ℝ, z, y] = line[ℝ, y, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hzby (left_mem_affineSpan_pair ℝ y b) hzy
  have e2 : line[ℝ, z, y] = line[ℝ, y, c] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hzcy (left_mem_affineSpan_pair ℝ y c) hzy
  have hcl : c ∈ line[ℝ, y, b] := by
    rw [← e1, e2]
    exact right_mem_affineSpan_pair ℝ y c
  have e3 : line[ℝ, b, c] = line[ℝ, y, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ y b) hcl hbc
  rw [e3]
  exact four_card hcap hb hc hy hzS hbc hyb.symm hzb.symm hyc.symm hzc.symm hzy.symm
    (right_mem_affineSpan_pair ℝ y b) hcl (left_mem_affineSpan_pair ℝ y b) hzby

/-- Different-witness records force a four-rich line through x,a, and y is outside it. -/
theorem different_witness_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²))
    {a b c x y z w : ℝ²} (ha : a ∈ S) (hx : x ∈ S) (hzw : z ≠ w)
    (hz : W S (x,y) (a,b) z) (hw : W S (x,y) (a,c) w) :
    (S.filter (fun v => v ∈ line[ℝ, x, a])).card = 4 ∧
      y ∉ line[ℝ, x, a] := by
  rcases hz with ⟨hzS, hxa, _, hzx, hza, hzy, _, hne, hzax, hzby⟩
  rcases hw with ⟨hwS, _, _, hwx, hwa, _, _, _, hwax, _⟩
  constructor
  · exact four_card hcap hx ha hzS hwS hxa hzx.symm hwx.symm hza.symm hwa.symm hzw
      (left_mem_affineSpan_pair ℝ x a) (right_mem_affineSpan_pair ℝ x a) hzax hwax
  · intro hyax
    have e1 : line[ℝ, z, y] = line[ℝ, x, a] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hzax hyax hzy
    have e2 : line[ℝ, z, y] = line[ℝ, y, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hzby (left_mem_affineSpan_pair ℝ y b) hzy
    exact hne (e1.symm.trans e2)

/-- A finite encoding into bounded fibers gives a product bound. -/
theorem card_le_mul_of_fiber_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → β) (k : ℕ)
    (hmap : ∀ a ∈ A, f a ∈ B)
    (hfib : ∀ b ∈ B, (A.filter (fun a => f a = b)).card ≤ k) :
    A.card ≤ B.card * k := by
  calc
    A.card = ∑ b ∈ B, (A.filter (fun a => f a = b)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _b ∈ B, k := Finset.sum_le_sum hfib
    _ = B.card * k := by simp

end
end OMA.Research.W05
