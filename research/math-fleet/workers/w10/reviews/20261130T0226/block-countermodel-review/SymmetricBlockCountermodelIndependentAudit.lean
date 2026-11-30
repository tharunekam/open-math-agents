import Mathlib

/-!
# A symmetric abstract obstruction to aggregate-overlap inference

This is a finite combinatorial research certificate. It does not assert planar
realizability, collinearity witnesses, or a refutation of any catalog statement.
Common neighbors range over the full vertex universe. Good partners include self.
-/

namespace Research.BlockCountermodel

open scoped BigOperators Classical
open Finset

abbrev Block (r : ℕ) := Fin r × Bool
abbrev Point (r k : ℕ) := Block r × Fin k
abbrev Vertex (r k : ℕ) := Point r k × Point r k
abbrev Cell (r : ℕ) := Block r × Block r

def flip {r : ℕ} (i : Block r) : Block r := (i.1, !i.2)
def flipCell {r : ℕ} (c : Cell r) : Cell r := (flip c.1, flip c.2)
def cell {r k : ℕ} (v : Vertex r k) : Cell r := (v.1.1, v.2.1)
def Active {r : ℕ} (c : Cell r) : Prop := c.1.1 ≠ c.2.1

instance {r : ℕ} : DecidablePred (@Active r) :=
  fun c => inferInstanceAs (Decidable (c.1.1 ≠ c.2.1))

def Q {r k : ℕ} (v u : Vertex r k) : Prop :=
  Active (cell v) ∧ cell u = flipCell (cell v)

instance {r k : ℕ} : DecidableRel (@Q r k) :=
  fun v u => inferInstanceAs
    (Decidable (Active (cell v) ∧ cell u = flipCell (cell v)))

def neighbors {r k : ℕ} (v : Vertex r k) : Finset (Vertex r k) :=
  univ.filter (Q v)

def common {r k : ℕ} (v w : Vertex r k) : Finset (Vertex r k) :=
  univ.filter (fun u => Q v u ∧ Q w u)

def PopularityBound {r k : ℕ} (M : ℕ) (Good : Finset (Vertex r k)) : Prop :=
  ∀ v ∈ Good, (Good.filter (fun w => M < (common v w).card)).card ≤ M

/-- Includes self, hence also bounds the row with self excluded. -/
def firstRow {r k : ℕ} (v : Vertex r k) : ℕ :=
  ∑ b : Point r k, (common v (v.1, b)).card

/-- Includes self, hence also bounds the row with self excluded. -/
def secondRow {r k : ℕ} (v : Vertex r k) : ℕ :=
  ∑ a : Point r k, (common v (a, v.2)).card

def directedIncidences (r k : ℕ) : ℕ :=
  ∑ v : Vertex r k, (neighbors v).card

@[simp] theorem flip_flip {r : ℕ} (i : Block r) : flip (flip i) = i := by
  rcases i with ⟨i, b⟩
  simp [flip]

@[simp] theorem flipCell_flipCell {r : ℕ} (c : Cell r) :
    flipCell (flipCell c) = c := by
  rcases c with ⟨i, j⟩
  simp [flipCell]

theorem flipCell_injective {r : ℕ} : Function.Injective (@flipCell r) :=
  Function.LeftInverse.injective flipCell_flipCell

@[simp] theorem active_flipCell {r : ℕ} (c : Cell r) :
    Active (flipCell c) ↔ Active c := by
  rfl

theorem flip_ne_self {r : ℕ} (i : Block r) : flip i ≠ i := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [flip]

theorem q_iff {r k : ℕ} (v u : Vertex r k) :
    Q v u ↔ v.1.1.1 ≠ v.2.1.1 ∧
      u.1.1 = flip v.1.1 ∧ u.2.1 = flip v.2.1 := by
  simp [Q, Active, cell, flipCell]

theorem q_symmetric {r k : ℕ} (v u : Vertex r k) : Q v u ↔ Q u v := by
  have forward : ∀ v u : Vertex r k, Q v u → Q u v := by
    intro v u h
    refine ⟨?_, ?_⟩
    · rw [h.2]
      exact (active_flipCell _).2 h.1
    · rw [h.2]
      exact (flipCell_flipCell _).symm
  exact ⟨forward v u, forward u v⟩

theorem q_swap_coordinates {r k : ℕ} (a b x y : Point r k) :
    Q (a, b) (x, y) ↔ Q (b, a) (y, x) := by
  simp only [q_iff]
  constructor
  · rintro ⟨h, hx, hy⟩
    exact ⟨h.symm, hy, hx⟩
  · rintro ⟨h, hy, hx⟩
    exact ⟨h.symm, hx, hy⟩

theorem q_exchange_first_endpoint {r k : ℕ} (a b x y : Point r k) :
    Q (a, b) (x, y) ↔ Q (x, b) (a, y) := by
  have forward : ∀ a b x y : Point r k, Q (a,b) (x,y) → Q (x,b) (a,y) := by
    intro a b x y h
    obtain ⟨hne, hx, hy⟩ := (q_iff _ _).1 h
    change a.1.1 ≠ b.1.1 at hne
    change x.1 = flip a.1 at hx
    apply (q_iff _ _).2
    refine ⟨?_, ?_, hy⟩
    · change x.1.1 ≠ b.1.1
      simpa only [hx, flip] using hne
    · rw [hx, flip_flip]
  exact ⟨forward a b x y, forward x b a y⟩

theorem q_exchange_second_endpoint {r k : ℕ} (a b x y : Point r k) :
    Q (a, b) (x, y) ↔ Q (a, y) (x, b) :=
  (q_swap_coordinates a b x y).trans
    ((q_exchange_first_endpoint b a y x).trans (q_swap_coordinates y a b x))

theorem q_four_distinct {r k : ℕ} {a b x y : Point r k}
    (h : Q (a,b) (x,y)) :
    a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y := by
  obtain ⟨hne, hx, hy⟩ := (q_iff _ _).1 h
  have hx0 : x.1.1 = a.1.1 := by
    simpa only [flip] using congrArg (fun i : Block r => i.1) hx
  have hy0 : y.1.1 = b.1.1 := by
    simpa only [flip] using congrArg (fun i : Block r => i.1) hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hab
    exact hne (congrArg (fun p : Point r k => p.1.1) hab)
  · intro hax
    have : flip a.1 = a.1 := hx.symm.trans (congrArg Prod.fst hax.symm)
    exact flip_ne_self _ this
  · intro hay
    exact hne ((congrArg (fun p : Point r k => p.1.1) hay).trans hy0)
  · intro hbx
    exact hne (((congrArg (fun p : Point r k => p.1.1) hbx).trans hx0).symm)
  · intro hby
    have : flip b.1 = b.1 := hy.symm.trans (congrArg Prod.fst hby.symm)
    exact flip_ne_self _ this
  · intro hxy
    exact hne (hx0.symm.trans ((congrArg (fun p : Point r k => p.1.1) hxy).trans hy0))

def neighborEquiv {r k : ℕ} (v : Vertex r k) (hv : Active (cell v)) :
    {u : Vertex r k // Q v u} ≃ Fin k × Fin k where
  toFun u := (u.val.1.2, u.val.2.2)
  invFun ab := ⟨((flip v.1.1, ab.1), (flip v.2.1, ab.2)), hv, rfl⟩
  left_inv u := by
    apply Subtype.ext
    obtain ⟨hne, hx, hy⟩ := (q_iff _ _).1 u.property
    apply Prod.ext <;> apply Prod.ext
    · exact hx.symm
    · rfl
    · exact hy.symm
    · rfl
  right_inv ab := by
    cases ab
    rfl

theorem neighbors_card_of_active {r k : ℕ} (v : Vertex r k)
    (hv : Active (cell v)) : (neighbors v).card = k ^ 2 := by
  rw [neighbors, ← Fintype.card_subtype]
  simpa [pow_two] using Fintype.card_congr (neighborEquiv v hv)

theorem neighbors_eq_empty_of_inactive {r k : ℕ} (v : Vertex r k)
    (hv : ¬ Active (cell v)) : neighbors v = ∅ := by
  ext u
  simp [neighbors, Q, hv]

theorem neighbors_card_le {r k : ℕ} (v : Vertex r k) :
    (neighbors v).card ≤ k ^ 2 := by
  by_cases hv : Active (cell v)
  · exact (neighbors_card_of_active v hv).le
  · simp [neighbors_eq_empty_of_inactive v hv]

theorem common_eq_neighbors {r k : ℕ} (v w : Vertex r k)
    (h : cell v = cell w) : common v w = neighbors v := by
  ext u
  simp [common, neighbors, Q, h]

theorem common_eq_empty_of_cell_ne {r k : ℕ} (v w : Vertex r k)
    (h : cell v ≠ cell w) : common v w = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨_, hvu, hwu⟩ := Finset.mem_filter.mp hu
  exact h (flipCell_injective (hvu.2.symm.trans hwu.2))

theorem common_card {r k : ℕ} (v w : Vertex r k) :
    (common v w).card =
      if Active (cell v) ∧ cell v = cell w then k ^ 2 else 0 := by
  by_cases h : cell v = cell w
  · rw [common_eq_neighbors v w h]
    by_cases hv : Active (cell v)
    · rw [if_pos ⟨hv,h⟩]
      exact neighbors_card_of_active v hv
    · simp [hv, neighbors_eq_empty_of_inactive v hv]
  · simp [h, common_eq_empty_of_cell_ne v w h]

def blockFiberEquiv {r k : ℕ} (i : Block r) :
    {p : Point r k // p.1 = i} ≃ Fin k where
  toFun p := p.val.2
  invFun a := ⟨(i,a),rfl⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext p.property.symm rfl
  right_inv a := rfl

theorem blockFiber_card {r k : ℕ} (i : Block r) :
    ((univ : Finset (Point r k)).filter (fun p => p.1 = i)).card = k := by
  rw [← Fintype.card_subtype]
  simpa using Fintype.card_congr (blockFiberEquiv (k:=k) i)

def inactiveCellEquiv {r : ℕ} :
    {c : Cell r // ¬ Active c} ≃ Fin r × (Bool × Bool) where
  toFun c := (c.val.1.1,(c.val.1.2,c.val.2.2))
  invFun t := ⟨((t.1,t.2.1),(t.1,t.2.2)),by simp [Active]⟩
  left_inv c := by
    apply Subtype.ext
    rcases c with ⟨⟨⟨i,b⟩,⟨j,d⟩⟩,h⟩
    have hij : i = j := by simpa [Active] using h
    cases hij
    rfl
  right_inv t := by
    rcases t with ⟨i,b,d⟩
    rfl

theorem inactiveCell_card (r : ℕ) :
    ((univ : Finset (Cell r)).filter (fun c => ¬ Active c)).card = 4*r := by
  rw [← Fintype.card_subtype]
  have h := Fintype.card_congr (@inactiveCellEquiv r)
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

theorem activeCell_card (r : ℕ) :
    ((univ : Finset (Cell r)).filter Active).card = 4*r*(r-1) := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Cell r))) Active
  rw [inactiveCell_card] at h
  have ht : (univ : Finset (Cell r)).card = 4*r*r := by
    simp [Cell, Block]
    ring
  rw [ht] at h
  have he : 4*r*(r-1) = 4*r*r - 4*r := by
    rw [Nat.mul_sub_left_distrib]
    simp
  omega

def inactiveVertexEquiv {r k : ℕ} :
    {v : Vertex r k // ¬ Active (cell v)} ≃
      {c : Cell r // ¬ Active c} × (Fin k × Fin k) where
  toFun v := (⟨cell v.val,v.property⟩,(v.val.1.2,v.val.2.2))
  invFun t := ⟨((t.1.val.1,t.2.1),(t.1.val.2,t.2.2)),t.1.property⟩
  left_inv v := by
    apply Subtype.ext
    rcases v with ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,h⟩
    rfl
  right_inv t := by
    rcases t with ⟨⟨⟨i,j⟩,h⟩,a,b⟩
    rfl

theorem inactiveVertex_card (r k : ℕ) :
    ((univ : Finset (Vertex r k)).filter (fun v => ¬ Active (cell v))).card =
      4*r*k^2 := by
  rw [← Fintype.card_subtype]
  have h := Fintype.card_congr (@inactiveVertexEquiv r k)
  rw [Fintype.card_prod, Fintype.card_prod] at h
  have hc : Fintype.card {c : Cell r // ¬ Active c} = 4*r := by
    rw [Fintype.card_subtype]
    exact inactiveCell_card r
  simpa [hc, pow_two, Nat.mul_assoc] using h

theorem vertex_card (r k : ℕ) : Fintype.card (Vertex r k) = (2*r*k)^2 := by
  simp [Vertex, Point, Block]
  ring

theorem firstRow_eq {r k : ℕ} (v : Vertex r k) :
    firstRow v = if Active (cell v) then k^3 else 0 := by
  unfold firstRow
  by_cases hv : Active (cell v)
  · simp only [common_card, hv, true_and, if_true]
    have hc (b : Point r k) : cell v = cell (v.1,b) ↔ b.1 = v.2.1 := by
      simp [cell, eq_comm]
    simp_rw [hc]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, blockFiber_card]
    ring
  · simp [common_card, hv]

theorem secondRow_eq {r k : ℕ} (v : Vertex r k) :
    secondRow v = if Active (cell v) then k^3 else 0 := by
  unfold secondRow
  by_cases hv : Active (cell v)
  · simp only [common_card, hv, true_and, if_true]
    have hc (a : Point r k) : cell v = cell (a,v.2) ↔ a.1 = v.1.1 := by
      simp [cell, eq_comm]
    simp_rw [hc]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, blockFiber_card]
    ring
  · simp [common_card, hv]

theorem firstRow_le {r k : ℕ} (v : Vertex r k) : firstRow v ≤ k^3 := by
  rw [firstRow_eq]
  split_ifs <;> omega

theorem secondRow_le {r k : ℕ} (v : Vertex r k) : secondRow v ≤ k^3 := by
  rw [secondRow_eq]
  split_ifs <;> omega

theorem directedIncidences_le (r k : ℕ) :
    directedIncidences r k ≤ (2*r*k)^2*k^2 := by
  unfold directedIncidences
  have h := Finset.sum_le_sum (s := (univ : Finset (Vertex r k)))
    (fun v _ => neighbors_card_le v)
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, vertex_card] using h

theorem scaled_aggregate_bounds {r k : ℕ} (hr : r = k^3) :
    (∀ v : Vertex r k, 2*k*firstRow v ≤ 2*r*k ∧
      2*k*secondRow v ≤ 2*r*k) ∧
    2*k^2*directedIncidences r k ≤ (2*r*k)^3 := by
  constructor
  · intro v
    constructor
    · calc
        2*k*firstRow v ≤ 2*k*k^3 := Nat.mul_le_mul_left _ (firstRow_le v)
        _ = 2*r*k := by rw [hr]; ring
    · calc
        2*k*secondRow v ≤ 2*k*k^3 := Nat.mul_le_mul_left _ (secondRow_le v)
        _ = 2*r*k := by rw [hr]; ring
  · calc
      2*k^2*directedIncidences r k ≤ 2*k^2*((2*r*k)^2*k^2) :=
        Nat.mul_le_mul_left _ (directedIncidences_le r k)
      _ = (2*r*k)^3 := by rw [hr]; ring

/-! Integrated checked auxiliary: GenericPopularityBound.lean. -/


theorem card_le_active_cells_mul_add_inactive
    {V C : Type*} [Fintype V] [Fintype C]
    (cell : V → C) (active : C → Prop) (Q : V → V → Prop)
    (M : ℕ) (Good : Finset V)
    (h_cell : ∀ v w, active (cell v) → cell w = cell v →
      M < ((Finset.univ : Finset V).filter (fun u => Q v u ∧ Q w u)).card)
    (h_good : ∀ v ∈ Good,
      (Good.filter (fun w =>
        M < ((Finset.univ : Finset V).filter (fun u => Q v u ∧ Q w u)).card)).card ≤ M) :
    Good.card ≤ M * ((Finset.univ : Finset C).filter active).card +
      ((Finset.univ : Finset V).filter (fun v => ¬ active (cell v))).card := by
  classical
  have h_fiber (c : C) (hc : active c) :
      (Good.filter (fun v => cell v = c)).card ≤ M := by
    by_cases hne : (Good.filter (fun v => cell v = c)).Nonempty
    · obtain ⟨v, hv⟩ := hne
      obtain ⟨hv_good, hv_cell⟩ := Finset.mem_filter.mp hv
      refine le_trans (Finset.card_le_card ?_) (h_good v hv_good)
      intro w hw
      obtain ⟨hw_good, hw_cell⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨hw_good, h_cell v w ?_ ?_⟩
      · simpa only [hv_cell] using hc
      · exact hw_cell.trans hv_cell.symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have h_active :
      (Good.filter (fun v => active (cell v))).card ≤
        M * ((Finset.univ : Finset C).filter active).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := cell) ?_ M ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro c hc
      refine le_trans (Finset.card_le_card ?_) (h_fiber c (Finset.mem_filter.mp hc).2)
      intro v hv
      obtain ⟨hv_active, hv_cell⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv_active).1, hv_cell⟩
  have h_inactive :
      (Good.filter (fun v => ¬ active (cell v))).card ≤
        ((Finset.univ : Finset V).filter (fun v => ¬ active (cell v))).card := by
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  calc
    Good.card = (Good.filter (fun v => active (cell v))).card +
        (Good.filter (fun v => ¬ active (cell v))).card :=
      (Good.card_filter_add_card_filter_not (fun v => active (cell v))).symm
    _ ≤ M * ((Finset.univ : Finset C).filter active).card +
        ((Finset.univ : Finset V).filter (fun v => ¬ active (cell v))).card :=
      Nat.add_le_add h_active h_inactive


/-! Integrated checked auxiliary: ParameterBounds.lean. -/


/-- A numerical half-density obstruction for the symmetric block construction. -/
theorem packing_lt_half {M k r g : ℕ} (hM : 4 * M < k ^ 2) (hr : 4 ≤ r)
    (hg : g ≤ 4 * r * (r - 1) * M + 4 * r * k ^ 2) :
    2 * g < (2 * r * k) ^ 2 := by
  have hrpos : 0 < r := by omega
  have hsub : 4 * r * (r - 1) * M ≤ 4 * r * r * M :=
    Nat.mul_le_mul_right M (Nat.mul_le_mul_left (4 * r) (Nat.sub_le r 1))
  have hmain : 4 * r * r * M < r * r * k ^ 2 := by
    calc
      4 * r * r * M = (r * r) * (4 * M) := by ring
      _ < (r * r) * k ^ 2 := Nat.mul_lt_mul_of_pos_left hM (Nat.mul_pos hrpos hrpos)
  have herror : 4 * r * k ^ 2 ≤ r * r * k ^ 2 := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (r * k ^ 2) hr
  nlinarith

/-- Explicit arbitrarily large parameters for the countermodel.
The quantified bound applies to every candidate number of good vertices. -/
theorem obstruction_parameters (M N : ℕ) :
    ∃ k r n : ℕ, 2 ≤ k ∧ M < k ^ 2 ∧ 4 * M < k ^ 2 ∧
      r = k ^ 3 ∧ n = 2 * r * k ∧ 4 ≤ r ∧ N ≤ n ∧
      ∀ g : ℕ, g ≤ 4 * r * (r - 1) * M + 4 * r * k ^ 2 → 2 * g < n ^ 2 := by
  let k := 2 * (M + 1) + N + 2
  let r := k ^ 3
  let n := 2 * r * k
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkM : 2 * (M + 1) ≤ k := by dsimp [k]; omega
  have hM : 4 * M < k ^ 2 := by nlinarith [sq_nonneg (M : ℤ)]
  have hr : 4 ≤ r := by
    dsimp [r]
    have h := Nat.pow_le_pow_left hk 3
    norm_num at h
    omega
  have hNk : N ≤ k := by dsimp [k]; omega
  have hkn : k ≤ n := by
    dsimp [n]
    have h := Nat.mul_le_mul_right k (show 1 ≤ 2 * r by omega)
    simpa using h
  refine ⟨k, r, n, hk, by omega, hM, rfl, rfl, hr, hNk.trans hkn, ?_⟩
  intro g hg
  exact packing_lt_half hM hr hg


theorem point_card (r k : ℕ) : Fintype.card (Point r k) = 2*r*k := by
  simp [Point, Block, Nat.mul_comm, Nat.mul_left_comm]

/-- Every active cell contains at most `M` good vertices. Inactive vertices are
charged in full. Common-neighbor counts use the full universe, not `Good`. -/
theorem good_card_bound {r k M : ℕ} (hM : M < k^2)
    (Good : Finset (Vertex r k)) (hGood : PopularityBound M Good) :
    Good.card ≤ 4*r*(r-1)*M + 4*r*k^2 := by
  have hcell (v w : Vertex r k) (hv : Active (cell v)) (hw : cell w = cell v) :
      M < ((univ : Finset (Vertex r k)).filter (fun u => Q v u ∧ Q w u)).card := by
    change M < (common v w).card
    rw [common_card, if_pos ⟨hv,hw.symm⟩]
    exact hM
  have h := card_le_active_cells_mul_add_inactive cell Active Q M Good
    (fun v w hv hw => by
      convert hcell v w hv hw using 1
      congr)
    (fun v hv => by
      convert hGood v hv using 1
      unfold common
      congr
      funext w
      congr)
  have h' : Good.card ≤ M * ((univ : Finset (Cell r)).filter Active).card +
      ((univ : Finset (Vertex r k)).filter (fun v => ¬ Active (cell v))).card := by
    convert h using 1
    congr
  rw [activeCell_card, inactiveVertex_card] at h'
  calc
    Good.card ≤ M*(4*r*(r-1)) + 4*r*k^2 := h'
    _ = 4*r*(r-1)*M + 4*r*k^2 := by ring

/-- No deletion of at most half the vertex universe can give uniform popularity
`M`, once the displayed explicit finite parameter inequalities hold. -/
theorem no_half_trimming {r k M : ℕ} (hM : 4*M < k^2) (hr : 4 ≤ r)
    (Bad : Finset (Vertex r k)) (hBad : 2*Bad.card ≤ (2*r*k)^2) :
    ¬ PopularityBound M (univ \ Bad) := by
  intro hGood
  have hcount := good_card_bound (M:=M) (by omega) (univ \ Bad) hGood
  have hsmall := packing_lt_half hM hr hcount
  have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bad)
  rw [Finset.card_univ, vertex_card] at htotal
  omega

/-- Arbitrarily large abstract countermodels with arbitrarily small normalized
row sums and directed incidence count, but no uniform popularity after a
half-universe deletion. The partner filter is spelled out and includes self.
There is no geometric realization assertion in this theorem. -/
theorem arbitrarily_large_obstruction (M N : ℕ) :
    ∃ k r n : ℕ, 2 ≤ k ∧ N ≤ k ∧ r = k^3 ∧ n = 2*r*k ∧ N ≤ n ∧
      Fintype.card (Point r k) = n ∧ Fintype.card (Vertex r k) = n^2 ∧
      (∀ v w : Vertex r k,
        ((univ : Finset (Vertex r k)).filter (fun u => Q v u ∧ Q w u)).card =
          if Active (cell v) ∧ cell v = cell w then k^2 else 0) ∧
      (∀ v : Vertex r k, 2*k*firstRow v ≤ n ∧ 2*k*secondRow v ≤ n) ∧
      2*k^2*directedIncidences r k ≤ n^3 ∧
      (∀ Good : Finset (Vertex r k),
        (∀ v ∈ Good, (Good.filter (fun w =>
          M < ((univ : Finset (Vertex r k)).filter (fun u => Q v u ∧ Q w u)).card)).card ≤ M) →
        Good.card ≤ 4*r*(r-1)*M + 4*r*k^2 ∧ 2*Good.card < n^2) ∧
      (∀ Bad : Finset (Vertex r k), 2*Bad.card ≤ n^2 →
        ¬ (∀ v ∈ (univ \ Bad), ((univ \ Bad).filter (fun w =>
          M < ((univ : Finset (Vertex r k)).filter (fun u => Q v u ∧ Q w u)).card)).card ≤ M)) := by
  obtain ⟨k,r,n,hk,hMk,h4M,hr,hn,hr4,hN,_⟩ := obstruction_parameters (M+N^2) N
  have hM : 4*M < k^2 := by omega
  have hNk : N ≤ k := by nlinarith
  have haggregate := scaled_aggregate_bounds hr
  refine ⟨k,r,n,hk,hNk,hr,hn,hN,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [hn] using point_card r k
  · simpa [hn] using vertex_card r k
  · exact common_card
  · simpa only [hn] using haggregate.1
  · simpa only [hn] using haggregate.2
  · intro Good hGood
    have hcount := good_card_bound (M:=M) (by omega) Good hGood
    exact ⟨hcount, by simpa only [hn] using packing_lt_half hM hr4 hcount⟩
  · intro Bad hBad
    exact no_half_trimming hM hr4 Bad (by simpa only [hn] using hBad)

end Research.BlockCountermodel

/-!
Independent statement guards. This appendix is appended to the exact frozen
author source bytes for one independent Lean invocation. It does not edit them.
The intended full-neighbor domain and self-inclusive partner filters are
spelled out again, independently of PopularityBound.
-/

namespace IndependentBlockCountermodelReview

open scoped BigOperators Classical

theorem relation_definition_guard {r k : _root_.Nat}
    (a b x y : (_root_.Fin r × _root_.Bool) × _root_.Fin k) :
    _root_.Research.BlockCountermodel.Q (a,b) (x,y) ↔
      a.1.1 ≠ b.1.1 ∧ x.1 = (a.1.1, !a.1.2) ∧ y.1 = (b.1.1, !b.1.2) := by
  exact _root_.Research.BlockCountermodel.q_iff (a,b) (x,y)

theorem q_symmetric_guard {r k : _root_.Nat}
    (v u : _root_.Research.BlockCountermodel.Vertex r k) :
    _root_.Research.BlockCountermodel.Q v u ↔
      _root_.Research.BlockCountermodel.Q u v := by
  exact _root_.Research.BlockCountermodel.q_symmetric v u

theorem line_exchange_guard {r k : _root_.Nat}
    (a b x y : _root_.Research.BlockCountermodel.Point r k) :
    _root_.Research.BlockCountermodel.Q (a,b) (x,y) ↔
      _root_.Research.BlockCountermodel.Q (b,a) (y,x) := by
  exact _root_.Research.BlockCountermodel.q_swap_coordinates a b x y

theorem first_endpoint_exchange_guard {r k : _root_.Nat}
    (a b x y : _root_.Research.BlockCountermodel.Point r k) :
    _root_.Research.BlockCountermodel.Q (a,b) (x,y) ↔
      _root_.Research.BlockCountermodel.Q (x,b) (a,y) := by
  exact _root_.Research.BlockCountermodel.q_exchange_first_endpoint a b x y

theorem second_endpoint_exchange_guard {r k : _root_.Nat}
    (a b x y : _root_.Research.BlockCountermodel.Point r k) :
    _root_.Research.BlockCountermodel.Q (a,b) (x,y) ↔
      _root_.Research.BlockCountermodel.Q (a,y) (x,b) := by
  exact _root_.Research.BlockCountermodel.q_exchange_second_endpoint a b x y

theorem six_endpoint_inequalities_guard {r k : _root_.Nat}
    {a b x y : _root_.Research.BlockCountermodel.Point r k}
    (h : _root_.Research.BlockCountermodel.Q (a,b) (x,y)) :
    a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y := by
  exact _root_.Research.BlockCountermodel.q_four_distinct h

theorem point_card_guard (r k : _root_.Nat) :
    _root_.Fintype.card ((_root_.Fin r × _root_.Bool) × _root_.Fin k) = 2*r*k := by
  exact _root_.Research.BlockCountermodel.point_card r k

theorem vertex_card_guard (r k : _root_.Nat) :
    _root_.Fintype.card
      (((_root_.Fin r × _root_.Bool) × _root_.Fin k) ×
       ((_root_.Fin r × _root_.Bool) × _root_.Fin k)) = (2*r*k)^2 := by
  exact _root_.Research.BlockCountermodel.vertex_card r k

theorem common_neighbors_guard {r k : _root_.Nat}
    (v w : _root_.Research.BlockCountermodel.Vertex r k) :
    ((_root_.Finset.univ : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k)).filter
      (fun u => _root_.Research.BlockCountermodel.Q v u ∧
        _root_.Research.BlockCountermodel.Q w u)).card =
      if v.1.1.1 ≠ v.2.1.1 ∧ (v.1.1,v.2.1) = (w.1.1,w.2.1) then k^2 else 0 := by
  exact _root_.Research.BlockCountermodel.common_card v w

theorem first_row_definition_guard {r k : _root_.Nat}
    (v : _root_.Research.BlockCountermodel.Vertex r k) :
    _root_.Research.BlockCountermodel.firstRow v =
      ∑ b : _root_.Research.BlockCountermodel.Point r k,
        ((_root_.Finset.univ : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k)).filter
          (fun u => _root_.Research.BlockCountermodel.Q v u ∧
            _root_.Research.BlockCountermodel.Q (v.1,b) u)).card := by
  rfl

theorem second_row_definition_guard {r k : _root_.Nat}
    (v : _root_.Research.BlockCountermodel.Vertex r k) :
    _root_.Research.BlockCountermodel.secondRow v =
      ∑ a : _root_.Research.BlockCountermodel.Point r k,
        ((_root_.Finset.univ : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k)).filter
          (fun u => _root_.Research.BlockCountermodel.Q v u ∧
            _root_.Research.BlockCountermodel.Q (a,v.2) u)).card := by
  rfl

theorem good_cardinality_guard {r k M : _root_.Nat} (hM : M < k^2)
    (Good : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k))
    (hGood : ∀ v ∈ Good, (Good.filter (fun w =>
      M < ((_root_.Finset.univ : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k)).filter
        (fun u => _root_.Research.BlockCountermodel.Q v u ∧
          _root_.Research.BlockCountermodel.Q w u)).card)).card ≤ M) :
    Good.card ≤ 4*r*(r-1)*M + 4*r*k^2 := by
  exact _root_.Research.BlockCountermodel.good_card_bound hM Good hGood

theorem no_half_trimming_guard {r k M : _root_.Nat}
    (hM : 4*M < k^2) (hr : 4 ≤ r)
    (Bad : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k))
    (hBad : 2*Bad.card ≤ (2*r*k)^2) :
    ¬ (∀ v ∈ (_root_.Finset.univ \ Bad), ((_root_.Finset.univ \ Bad).filter (fun w =>
      M < ((_root_.Finset.univ : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k)).filter
        (fun u => _root_.Research.BlockCountermodel.Q v u ∧
          _root_.Research.BlockCountermodel.Q w u)).card)).card ≤ M) := by
  exact _root_.Research.BlockCountermodel.no_half_trimming hM hr Bad hBad

theorem scaled_aggregate_bounds_guard {r k : _root_.Nat} (hr : r = k^3) :
    (∀ v : _root_.Research.BlockCountermodel.Vertex r k,
      2*k*_root_.Research.BlockCountermodel.firstRow v ≤ 2*r*k ∧
      2*k*_root_.Research.BlockCountermodel.secondRow v ≤ 2*r*k) ∧
    2*k^2*_root_.Research.BlockCountermodel.directedIncidences r k ≤ (2*r*k)^3 := by
  exact _root_.Research.BlockCountermodel.scaled_aggregate_bounds hr

theorem arbitrarily_large_obstruction_guard (M N : _root_.Nat) :
    ∃ k r n : _root_.Nat, 2 ≤ k ∧ N ≤ k ∧ r = k^3 ∧ n = 2*r*k ∧ N ≤ n ∧
      _root_.Fintype.card (_root_.Research.BlockCountermodel.Point r k) = n ∧
      _root_.Fintype.card (_root_.Research.BlockCountermodel.Vertex r k) = n^2 ∧
      (∀ v w : _root_.Research.BlockCountermodel.Vertex r k,
        ((_root_.Finset.univ : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k)).filter
          (fun u => _root_.Research.BlockCountermodel.Q v u ∧
            _root_.Research.BlockCountermodel.Q w u)).card =
          if _root_.Research.BlockCountermodel.Active (_root_.Research.BlockCountermodel.cell v) ∧
            _root_.Research.BlockCountermodel.cell v = _root_.Research.BlockCountermodel.cell w
          then k^2 else 0) ∧
      (∀ v : _root_.Research.BlockCountermodel.Vertex r k,
        2*k*_root_.Research.BlockCountermodel.firstRow v ≤ n ∧
        2*k*_root_.Research.BlockCountermodel.secondRow v ≤ n) ∧
      2*k^2*_root_.Research.BlockCountermodel.directedIncidences r k ≤ n^3 ∧
      (∀ Good : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k),
        (∀ v ∈ Good, (Good.filter (fun w =>
          M < ((_root_.Finset.univ : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k)).filter
            (fun u => _root_.Research.BlockCountermodel.Q v u ∧
              _root_.Research.BlockCountermodel.Q w u)).card)).card ≤ M) →
        Good.card ≤ 4*r*(r-1)*M + 4*r*k^2 ∧ 2*Good.card < n^2) ∧
      (∀ Bad : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k), 2*Bad.card ≤ n^2 →
        ¬ (∀ v ∈ (_root_.Finset.univ \ Bad), ((_root_.Finset.univ \ Bad).filter (fun w =>
          M < ((_root_.Finset.univ : _root_.Finset (_root_.Research.BlockCountermodel.Vertex r k)).filter
            (fun u => _root_.Research.BlockCountermodel.Q v u ∧
              _root_.Research.BlockCountermodel.Q w u)).card)).card ≤ M)) := by
  exact _root_.Research.BlockCountermodel.arbitrarily_large_obstruction M N

end IndependentBlockCountermodelReview

#print axioms _root_.IndependentBlockCountermodelReview.relation_definition_guard
#print axioms _root_.IndependentBlockCountermodelReview.q_symmetric_guard
#print axioms _root_.IndependentBlockCountermodelReview.line_exchange_guard
#print axioms _root_.IndependentBlockCountermodelReview.first_endpoint_exchange_guard
#print axioms _root_.IndependentBlockCountermodelReview.second_endpoint_exchange_guard
#print axioms _root_.IndependentBlockCountermodelReview.six_endpoint_inequalities_guard
#print axioms _root_.IndependentBlockCountermodelReview.point_card_guard
#print axioms _root_.IndependentBlockCountermodelReview.vertex_card_guard
#print axioms _root_.IndependentBlockCountermodelReview.common_neighbors_guard
#print axioms _root_.IndependentBlockCountermodelReview.first_row_definition_guard
#print axioms _root_.IndependentBlockCountermodelReview.second_row_definition_guard
#print axioms _root_.IndependentBlockCountermodelReview.good_cardinality_guard
#print axioms _root_.IndependentBlockCountermodelReview.no_half_trimming_guard
#print axioms _root_.IndependentBlockCountermodelReview.scaled_aggregate_bounds_guard
#print axioms _root_.IndependentBlockCountermodelReview.arbitrarily_large_obstruction_guard
