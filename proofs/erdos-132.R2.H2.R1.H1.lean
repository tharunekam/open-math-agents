import OMAReductions.R_erdos_132_R2_H2_R1
import Mathlib

-- Step erdos-132.R2.H2.R1.H1 of reduction erdos-132.R2.H2.R1
-- Credit: @tharunekam

/-!
The four vertices of two equilateral triangles sharing an edge have five pairs
at their common side length. The same rhombus appears in StanislavHronek94's
and leandromusser's Erdős 94 reviews, upstream issues #193201 and #195367.
We use the coordinates from #195367. For the present Erdős 132 step, the
upstream rank bound for the second convex peel supplies the layer hypothesis.
-/

namespace OMA.Erdos132Rhombus

open Finset
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma coordinate_ne {a b c d : ℝ} (h : a ≠ c) :
    (!₂[a, b] : Plane) ≠ !₂[c, d] := by
  intro eq
  apply h
  simpa using congrArg (fun p : Plane => p 0) eq

private lemma side_length (a b c d : ℝ) (h : (a - c) ^ 2 + (b - d) ^ 2 = 4) :
    dist (!₂[a, b] : Plane) !₂[c, d] = 2 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  change Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) = 2
  rw [h]
  norm_num

private lemma refute_of_five_edges (a b c d : Plane)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (dab : dist a b = 2) (dbc : dist b c = 2) (dcd : dist c d = 2)
    (dad : dist a d = 2) (dbd : dist b d = 2) :
    ¬ OMA.R_erdos_132_R2_H2_R1.H1 := by
  classical
  let A : Finset Plane := {a, b, c, d}
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  have ha : a ∈ A := by simp [A]
  have hb : b ∈ A := by simp [A]
  have nA : A.card = 4 := by simp [A, hab, hac, had, hbc, hbd, hcd]
  have classify (x y : Plane) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
      dist x y = 2 ∨ (x = a ∧ y = c) ∨ (x = c ∧ y = a) := by
    simp only [A, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | exact (hne rfl).elim
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | left; assumption
      | left; rw [dist_comm]; assumption
  have spectrum : D ⊆ {2, dist a c} := by
    intro r hr
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
    change dist x y ∈ ({2, dist a c} : Finset ℝ)
    rcases classify x y hx hy hne with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [e]
    · simp
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (dist_comm _ _)))
  have nD : D.card ≤ 2 :=
    (card_le_card spectrum).trans ((card_insert_le _ _).trans (by simp))
  have two_mem : (2 : ℝ) ∈ D :=
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, dab⟩
  have ranked : (D.filter (fun r => 2 < r)).card < 2 := by
    have sub : D.filter (fun r => 2 < r) ⊆ {dist a c} := by
      intro r hr
      obtain ⟨hrD, hgt⟩ := mem_filter.mp hr
      rcases mem_insert.mp (spectrum hrD) with heq | hsingle
      · subst r
        exact (lt_irrefl (2 : ℝ) hgt).elim
      · exact hsingle
    have h := card_le_card sub
    rw [card_singleton] at h
    omega
  let peel := fun S : Finset Plane =>
    S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _))
  have outer : 0 < (A \ peel^[2] A).card := by
    apply Finset.card_pos.mpr
    refine ⟨a, Finset.mem_sdiff.mpr ⟨ha, ?_⟩⟩
    intro hin
    have low := OMA.R_erdos_132_R2.upper_rank_ge_of_mem_peel A 2 hin hb
    change 2 ≤ (D.filter (fun r => dist a b < r)).card at low
    rw [dab] at low
    omega
  let E : Finset (Plane × Plane) := {(a, c), (c, a)}
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = 2)
  have ordinary : A.offDiag \ E ⊆ F := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hpair, hexc⟩ := mem_sdiff.mp hxy
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hpair
    refine mem_filter.mpr ⟨hpair, ?_⟩
    rcases classify x y hx hy hne with edge | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact edge
    · exact (hexc (by simp [E])).elim
    · exact (hexc (by simp [E])).elim
  have exceptional_count : E.card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have all_count := Finset.offDiag_card (s := A)
  rw [nA] at all_count
  have remaining := Finset.le_card_sdiff E A.offDiag
  have included := Finset.card_le_card ordinary
  have many : 5 ≤ pairMultiplicity A 2 := by
    change 5 ≤ F.card / 2
    omega
  intro claim
  have few : D.card + 2 ≤ A.card / 2 + 2 := by omega
  have layers : A.card < (4 * 2 - 3) * (A \ peel^[2] A).card := by omega
  have upper := claim 2 (by decide) A few layers 2 two_mem ranked
  omega

end OMA.Erdos132Rhombus

theorem OMA.disproof : ¬ (OMA.R_erdos_132_R2_H2_R1.H1) := by
  apply OMA.Erdos132Rhombus.refute_of_five_edges
    (!₂[0, 0]) (!₂[2, 0]) (!₂[3, Real.sqrt 3]) (!₂[1, Real.sqrt 3])
  all_goals first | exact OMA.Erdos132Rhombus.coordinate_ne (by norm_num) | skip
  all_goals
    apply OMA.Erdos132Rhombus.side_length
    norm_num
