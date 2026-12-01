import OMAStatements.S_mo_107955
import Mathlib

/-!
Private, uncompiled candidate for the literal registered MO107955 statement.

The method is the classical finite random-ordering argument. Existing main
sources already use permutation averaging: Erdos643's `OMA_H2.perm_avg`
averages functions of pairs of set images, and Erdos920's increasing-tuple
lemmas count orderings with a factorial saving. The present proof specializes
finite averaging to the full closed-neighborhood rank distribution and then
constructs the original capped earlier-neighbor witnesses. No new general
averaging principle is claimed. All helper proofs are self-contained here;
no unmerged proof imports or stronger target assumptions are used.
-/

open scoped BigOperators

namespace OMA.MO107955Preparation

section Rank

variable {α : Type*} [LinearOrder α]

private def relRank (s : Finset α) (σ : Equiv.Perm α) (v : α) : ℕ :=
  (s.filter fun u => σ u < σ v).card

private theorem sum_ranks (s : Finset α) (f : ℕ → ℚ) :
    (∑ w ∈ s, f ((s.filter fun z => z < w).card)) =
      ∑ j ∈ Finset.range s.card, f j := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (hlt a h)
    have htop : (insert a s).filter (fun z => z < a) = s := by
      ext z
      constructor
      · intro hz
        rcases Finset.mem_filter.mp hz with ⟨hz, hza⟩
        rcases Finset.mem_insert.mp hz with h | h
        · subst z
          exact ((lt_irrefl a) hza).elim
        · exact h
      · intro hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz, hlt z hz⟩
    have hsmall : ∀ w ∈ s,
        (insert a s).filter (fun z => z < w) = s.filter (fun z => z < w) := by
      intro w hw
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hz, hzw⟩
        · exact (lt_asymm (hlt w hw) hzw).elim
        · exact ⟨hz, hzw⟩
      · rintro ⟨hz, hzw⟩
        exact ⟨Or.inr hz, hzw⟩
    calc
      (∑ w ∈ insert a s, f (((insert a s).filter fun z => z < w).card)) =
          f s.card + ∑ w ∈ s, f ((s.filter fun z => z < w).card) := by
        rw [Finset.sum_insert ha, htop]
        congr 1
        apply Finset.sum_congr rfl
        intro w hw
        rw [hsmall w hw]
      _ = ∑ j ∈ Finset.range (insert a s).card, f j := by
        rw [Finset.card_insert_of_notMem ha, Finset.sum_range_succ, ih]
        exact add_comm _ _

private theorem sum_relRanks (s : Finset α) (σ : Equiv.Perm α) (f : ℕ → ℚ) :
    (∑ w ∈ s, f (relRank s σ w)) = ∑ j ∈ Finset.range s.card, f j := by
  classical
  have hcard (w : α) :
      ((s.map σ.toEmbedding).filter (fun z => z < σ w)).card = relRank s σ w := by
    simp only [Finset.filter_map, Finset.card_map, relRank]
    rfl
  calc
    (∑ w ∈ s, f (relRank s σ w)) =
        ∑ w ∈ s, f (((s.map σ.toEmbedding).filter fun z => z < σ w).card) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [hcard w]
    _ = ∑ w ∈ s.map σ.toEmbedding,
        f (((s.map σ.toEmbedding).filter fun z => z < w).card) := by
      rw [Finset.sum_map]
      rfl
    _ = ∑ j ∈ Finset.range (s.map σ.toEmbedding).card, f j :=
      sum_ranks _ f
    _ = ∑ j ∈ Finset.range s.card, f j := by rw [Finset.card_map]

private def twist (v w : α) (σ : Equiv.Perm α) : Equiv.Perm α :=
  (Equiv.swap v w).trans σ

private theorem twist_involutive (v w : α) : Function.Involutive (twist v w) := by
  intro σ
  apply Equiv.ext
  intro z
  simp [twist, Equiv.trans_apply, Equiv.swap_apply_self]

private theorem swap_mem {s : Finset α} {v w z : α}
    (hv : v ∈ s) (hw : w ∈ s) (hz : z ∈ s) : Equiv.swap v w z ∈ s := by
  by_cases hzv : z = v
  · subst z
    simpa using hw
  by_cases hzw : z = w
  · subst z
    simpa using hv
  simpa [Equiv.swap_apply_of_ne_of_ne hzv hzw] using hz

private theorem rank_twist (s : Finset α) (σ : Equiv.Perm α) {v w : α}
    (hv : v ∈ s) (hw : w ∈ s) :
    relRank s (twist v w σ) v = relRank s σ w := by
  classical
  unfold relRank
  apply Finset.card_bij (fun z _ => Equiv.swap v w z)
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz, hlt⟩
    refine Finset.mem_filter.mpr ⟨swap_mem hv hw hz, ?_⟩
    simpa only [twist, Equiv.trans_apply, Equiv.swap_apply_left] using hlt
  · intro x _ y _ hxy
    exact (Equiv.swap v w).injective hxy
  · intro z hz
    refine ⟨Equiv.swap v w z, ?_, Equiv.swap_apply_self v w z⟩
    rcases Finset.mem_filter.mp hz with ⟨hz, hlt⟩
    refine Finset.mem_filter.mpr ⟨swap_mem hv hw hz, ?_⟩
    simpa only [twist, Equiv.trans_apply, Equiv.swap_apply_self,
      Equiv.swap_apply_left] using hlt

variable [Fintype α]

private theorem rank_average (s : Finset α) {v : α} (hv : v ∈ s) (f : ℕ → ℚ) :
    (s.card : ℚ) * (∑ σ : Equiv.Perm α, f (relRank s σ v)) =
      (Fintype.card (Equiv.Perm α) : ℚ) * ∑ j ∈ Finset.range s.card, f j := by
  classical
  have hperm (w : α) :
      (∑ σ : Equiv.Perm α, f (relRank s (twist v w σ) v)) =
        ∑ σ : Equiv.Perm α, f (relRank s σ v) := by
    exact Fintype.sum_bijective (twist v w) (twist_involutive v w).bijective
      _ _ (fun _ => rfl)
  have hranks (σ : Equiv.Perm α) :
      (∑ w ∈ s, f (relRank s (twist v w σ) v)) =
        ∑ j ∈ Finset.range s.card, f j := by
    calc
      _ = ∑ w ∈ s, f (relRank s σ w) := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [rank_twist s σ hv hw]
      _ = _ := sum_relRanks s σ f
  calc
    (s.card : ℚ) * (∑ σ : Equiv.Perm α, f (relRank s σ v)) =
        ∑ _w ∈ s, ∑ σ : Equiv.Perm α, f (relRank s σ v) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ w ∈ s, ∑ σ : Equiv.Perm α, f (relRank s (twist v w σ) v) := by
      apply Finset.sum_congr rfl
      intro w _
      exact (hperm w).symm
    _ = ∑ σ : Equiv.Perm α, ∑ w ∈ s, f (relRank s (twist v w σ) v) :=
      Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm α, ∑ j ∈ Finset.range s.card, f j := by
      apply Finset.sum_congr rfl
      intro σ _
      exact hranks σ
    _ = (Fintype.card (Equiv.Perm α) : ℚ) *
        ∑ j ∈ Finset.range s.card, f j := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Rank

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def earlier (σ : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (G.neighborFinset v).filter fun u => σ u < σ v

private theorem rank_closed (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    relRank (insert v (G.neighborFinset v)) σ v = (earlier G σ v).card := by
  simp [relRank, earlier, Finset.filter_insert]

private theorem vertex_average (k : ℕ) (v : Fin n) :
    (∑ σ : Equiv.Perm (Fin n), ((min k (earlier G σ v).card : ℕ) : ℚ)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
        OMA.S_mo_107955.gain k (G.degree v) := by
  classical
  have hn : v ∉ G.neighborFinset v := by simp
  have hc : (insert v (G.neighborFinset v)).card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem hn, SimpleGraph.card_neighborFinset_eq_degree]
  have h := rank_average (insert v (G.neighborFinset v))
    (Finset.mem_insert_self v _) (fun j => ((min k j : ℕ) : ℚ))
  have hden : (G.degree v : ℚ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hden
  calc
    ((G.degree v : ℚ) + 1) *
        (∑ σ : Equiv.Perm (Fin n), ((min k (earlier G σ v).card : ℕ) : ℚ)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
          ∑ j ∈ Finset.range (G.degree v + 1), ((min k j : ℕ) : ℚ) := by
      simpa only [hc, rank_closed, Nat.cast_add, Nat.cast_one] using h
    _ = ((G.degree v : ℚ) + 1) *
        ((Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
          OMA.S_mo_107955.gain k (G.degree v)) := by
      unfold OMA.S_mo_107955.gain
      push_cast
      field_simp [hden] <;> ring

private theorem exists_good_order (k : ℕ) :
    ∃ σ : Equiv.Perm (Fin n),
      (∑ v, OMA.S_mo_107955.gain k (G.degree v)) ≤
        ∑ v, ((min k (earlier G σ v).card : ℕ) : ℚ) := by
  classical
  have hsum :
      (∑ σ : Equiv.Perm (Fin n), ∑ v, ((min k (earlier G σ v).card : ℕ) : ℚ)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
          ∑ v, OMA.S_mo_107955.gain k (G.degree v) := by
    calc
      _ = ∑ v, ∑ σ : Equiv.Perm (Fin n),
          ((min k (earlier G σ v).card : ℕ) : ℚ) := Finset.sum_comm
      _ = ∑ v, (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
          OMA.S_mo_107955.gain k (G.degree v) := by
        apply Finset.sum_congr rfl
        intro v _
        exact vertex_average G k v
      _ = _ := by rw [Finset.mul_sum]
  have hle :
      (∑ _σ : Equiv.Perm (Fin n), ∑ v, OMA.S_mo_107955.gain k (G.degree v)) ≤
        ∑ σ : Equiv.Perm (Fin n), ∑ v, ((min k (earlier G σ v).card : ℕ) : ℚ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum.symm.le
  obtain ⟨σ, _, hσ⟩ := Finset.exists_le_of_sum_le
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) Finset.univ_nonempty hle
  exact ⟨σ, hσ⟩

end Graph

end OMA.MO107955Preparation

theorem OMA.solution : type_of% @OMA.S_mo_107955.main := by
  intro n k G _
  classical
  obtain ⟨σ, hσ⟩ := OMA.MO107955Preparation.exists_good_order G k
  have hback : ∀ v : Fin n, ∃ b : Finset (Fin n),
      b ⊆ OMA.MO107955Preparation.earlier G σ v ∧
      b.card = min k (OMA.MO107955Preparation.earlier G σ v).card := by
    intro v
    exact Finset.exists_subset_card_eq (Nat.min_le_right _ _)
  choose back hsub hcard using hback
  refine ⟨fun v => (σ v).val, back, ?_, ?_⟩
  · intro v
    constructor
    · rw [hcard v]
      exact Nat.min_le_left _ _
    · intro u hu
      have hh := Finset.mem_filter.mp (hsub v hu)
      exact ⟨(SimpleGraph.mem_neighborFinset G v u).mp hh.1, hh.2⟩
  · calc
      (∑ v, OMA.S_mo_107955.gain k (G.degree v)) ≤
          ∑ v, ((min k (OMA.MO107955Preparation.earlier G σ v).card : ℕ) : ℚ) := hσ
      _ = ∑ v, ((back v).card : ℚ) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hcard v]
