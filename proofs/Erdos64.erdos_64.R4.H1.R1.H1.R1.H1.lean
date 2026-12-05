import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1
import Mathlib

/-!
# Eight-cycles in square-free four-regular graphs of order at most twenty

Start from one named vertex and saturate a chosen vertex in each partial graph. List all feasible sets of already named neighbors and then name its remaining neighbors consecutively. Distinct paths witness forbidden squares and eight-cycles. Each surviving extension embeds an earlier, independently verified representative.
-/

namespace W141

open SimpleGraph

/-- Extend a list of distinct named vertices by precisely the as yet unnamed neighbors of
`c`. The number of old and new neighbors is the full degree. -/
theorem name_new_neighbors {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (c : W) :
    ∃ ys : List W,
      (xs ++ ys).Nodup ∧
      (∀ w, w ∈ ys ↔ G.Adj c w ∧ w ∉ xs) ∧
      (xs.filter (fun w => decide (G.Adj c w))).length + ys.length = G.degree c ∧
      (xs ++ ys).length ≤ Fintype.card W := by
  classical
  let fresh := G.neighborFinset c \ xs.toFinset
  let ys := fresh.toList
  let old := xs.filter (fun w => decide (G.Adj c w))
  have hy (w : W) : w ∈ ys ↔ G.Adj c w ∧ w ∉ xs := by
    simp [ys, fresh, SimpleGraph.mem_neighborFinset]
  have disj (a : W) (ha : a ∈ xs) (b : W) (hb : b ∈ ys) : a ≠ b := by
    rintro rfl
    exact ((hy a).mp hb).2 ha
  have hxy : (xs ++ ys).Nodup := List.nodup_append.mpr ⟨hx, fresh.nodup_toList, disj⟩
  have ho (w : W) : w ∈ old ↔ w ∈ xs ∧ G.Adj c w := by simp [old]
  have hold : old.Nodup := List.Pairwise.filter _ hx
  have hboth : (old ++ ys).Nodup := by
    refine List.nodup_append.mpr ⟨hold, fresh.nodup_toList, ?_⟩
    exact fun a ha => disj a ((ho a).mp ha).1
  have heq : (old ++ ys).toFinset = G.neighborFinset c := by
    ext w
    simp only [List.mem_toFinset, List.mem_append, ho, hy, SimpleGraph.mem_neighborFinset]
    tauto
  have hcount := congrArg Finset.card heq
  rw [List.toFinset_card_of_nodup hboth, List.length_append,
    SimpleGraph.card_neighborFinset_eq_degree] at hcount
  have hbound := Finset.card_le_univ (xs ++ ys).toFinset
  rw [List.toFinset_card_of_nodup hxy] at hbound
  exact ⟨ys, hxy, hy, hcount, hbound⟩

end W141

namespace W141

open SimpleGraph

/-- Interpret a numerical vertex name. Every name used in a witness is in range. -/
def named {V : Type*} (xs : List V) (fallback : V) (i : ℕ) : V :=
  (xs[i]?).getD fallback

theorem named_of_lt {V : Type*} (xs : List V) (fallback : V) {i : ℕ} (hi : i < xs.length) :
    named xs fallback i = xs[i] := by
  have h : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  exact congrArg (fun x : Option V => x.getD fallback) h

theorem named_injective_on_indices {V : Type*} {xs : List V} (hx : xs.Nodup)
    (fallback : V) {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length)
    (h : named xs fallback i = named xs fallback j) : i = j := by
  have eq : xs.get ⟨i, hi⟩ = xs.get ⟨j, hj⟩ := by
    simpa only [named_of_lt xs fallback hi, named_of_lt xs fallback hj, List.get_eq_getElem] using h
  exact congrArg Fin.val (hx.injective_get eq)

/-- A simple path on four or eight named vertices forbids the closing edge in a graph
with neither cycle. Only witness vertices and edges enter the argument. -/
theorem no_closing_edge {V : Type*} (G : SimpleGraph V)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G)
    {xs : List V} (hx : xs.Nodup) (fallback : V)
    (p : List ℕ) (hne : p ≠ []) (hlen : p.length = 4 ∨ p.length = 8)
    (hd : p.Nodup) (bound : ∀ i ∈ p, i < xs.length)
    (chain : p.IsChain (fun i j => G.Adj (named xs fallback i) (named xs fallback j))) :
    ¬ G.Adj (named xs fallback (p.head hne)) (named xs fallback (p.getLast hne)) := by
  intro closing
  let f := named xs fallback
  have mapped : (p.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hd
    intro i j hi hj hij heq
    exact hij (named_injective_on_indices hx fallback (bound i hi) (bound j hj) heq)
  have ring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G (p.map f)
    (by rw [List.length_map]; omega) mapped ((List.isChain_map f).mpr chain)
    (fun h => by simpa only [List.getLast_map, List.head_map] using closing.symm)
  rw [List.length_map] at ring
  rcases hlen with h | h
  · rw [h] at ring
    exact h4 ring
  · rw [h] at ring
    exact h8 ring

end W141

namespace W141

open SimpleGraph

/-- Numerical names for the previously encountered neighbors of a vertex. -/
def oldNeighborIds {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (fallback c : W) : Finset ℕ :=
  (Finset.range xs.length).filter (fun i => G.Adj c (named xs fallback i))

theorem oldNeighborIds_spec {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (fallback c : W) (i : ℕ) :
    i ∈ oldNeighborIds G xs fallback c ↔ i < xs.length ∧ G.Adj c (named xs fallback i) := by
  simp [oldNeighborIds]

theorem named_mem {W : Type*} (xs : List W) (fallback : W) {i : ℕ}
    (hi : i < xs.length) : named xs fallback i ∈ xs := by
  rw [named_of_lt xs fallback hi]
  exact List.getElem_mem hi

theorem exists_named {W : Type*} (xs : List W) (fallback : W) {w : W}
    (hw : w ∈ xs) : ∃ i < xs.length, named xs fallback i = w := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hw
  exact ⟨i, hi, (named_of_lt xs fallback hi).trans heq⟩

theorem oldNeighborIds_count {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (hx : xs.Nodup) (fallback c : W) :
    (oldNeighborIds G xs fallback c).card =
      (xs.filter (fun w => decide (G.Adj c w))).length := by
  classical
  let f := named xs fallback
  let ids := oldNeighborIds G xs fallback c
  let old := xs.filter (fun w => decide (G.Adj c w))
  have inj : Set.InjOn f (ids : Set ℕ) := by
    intro i hi j hj h
    exact named_injective_on_indices hx fallback
      ((oldNeighborIds_spec G xs fallback c i).mp hi).1
      ((oldNeighborIds_spec G xs fallback c j).mp hj).1 h
  have image : ids.image f = old.toFinset := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨bound, adj⟩ := (oldNeighborIds_spec G xs fallback c i).mp hi
      simpa [old, f, adj] using named_mem xs fallback bound
    · intro hw
      have h : w ∈ xs ∧ G.Adj c w := by simpa [old] using hw
      obtain ⟨i, bound, hi⟩ := exists_named xs fallback h.1
      exact Finset.mem_image.mpr ⟨i, (oldNeighborIds_spec G xs fallback c i).mpr
        ⟨bound, hi.symm ▸ h.2⟩, hi⟩
  have hcard := congrArg Finset.card image
  rw [Finset.card_image_iff.mpr inj, List.toFinset_card_of_nodup (List.Pairwise.filter _ hx)] at hcard
  exact hcard

/-- Split the four actual neighbors into old numerical names and a fresh list. -/
theorem exact_growth {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 4) (limit : Fintype.card W ≤ 20)
    (xs : List W) (hx : xs.Nodup) (fallback c : W) :
    ∃ ys : List W,
      (xs ++ ys).Nodup ∧ (∀ w, w ∈ ys ↔ G.Adj c w ∧ w ∉ xs) ∧
      (oldNeighborIds G xs fallback c).card + ys.length = 4 ∧ (xs ++ ys).length ≤ 20 := by
  obtain ⟨ys, hxy, hmem, hdegree, hbound⟩ := name_new_neighbors G xs hx c
  refine ⟨ys, hxy, hmem, ?_, hbound.trans limit⟩
  rwa [oldNeighborIds_count G xs hx fallback c, ← regular c]

end W141

namespace W141

open SimpleGraph

/-- Four distinct known neighbor names exhaust the neighbors of a degree-four vertex. -/
theorem oldNeighborIds_eq_of_four {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (fallback c : W)
    (degree : G.degree c = 4) {known : Finset ℕ}
    (sub : known ⊆ oldNeighborIds G xs fallback c) (full : known.card = 4) :
    oldNeighborIds G xs fallback c = known := by
  obtain ⟨ys, _, _, count, _⟩ := name_new_neighbors G xs hx c
  refine (Finset.eq_of_subset_of_card_le sub ?_).symm
  rw [oldNeighborIds_count G xs hx fallback c, full]
  omega

theorem no_additional_neighbor {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (fallback c : W)
    (degree : G.degree c = 4) {known : Finset ℕ}
    (sub : known ⊆ oldNeighborIds G xs fallback c) (full : known.card = 4)
    {i : ℕ} (hi : i < xs.length) (absent : i ∉ known) :
    ¬ G.Adj c (named xs fallback i) := by
  intro h
  have mem := (oldNeighborIds_spec G xs fallback c i).mpr ⟨hi, h⟩
  rw [oldNeighborIds_eq_of_four G xs hx fallback c degree sub full] at mem
  exact absent mem

end W141

namespace W141

open SimpleGraph

abbrev Edges := List (ℕ × ℕ)

/-- Every recorded ordered pair names an actual edge between vertices already discovered. -/
structure Realizes {W : Type*} (G : SimpleGraph W) (xs : List W) (fb : W)
    (k : ℕ) (E : Edges) : Prop where
  length_eq : xs.length = k
  nodup : xs.Nodup
  edge : ∀ e ∈ E, e.1 < k ∧ e.2 < k ∧ G.Adj (named xs fb e.1) (named xs fb e.2)

/-- Add the pivot's old neighbors in increasing order, then its freshly named neighbors. -/
def growEdges (E : Edges) (i k : ℕ) (B : Finset ℕ) : Edges :=
  E ++ ((List.range k).filter (fun j => decide (j ∈ B))).map (fun j => (i, j)) ++
    (List.range (4 - B.card)).map (fun j => (i, k + j))

theorem named_append_old {W : Type*} {xs : List W} (ys : List W) (fb : W) {j : ℕ}
    (hj : j < xs.length) : named (xs ++ ys) fb j = named xs fb j := by
  simp only [named, List.getElem?_append_left hj]

theorem named_append_new {W : Type*} (xs ys : List W) (fb : W) (j : ℕ) :
    named (xs ++ ys) fb (xs.length + j) = named ys fb j := by
  have bound : xs.length ≤ xs.length + j := by omega
  have index : xs.length + j - xs.length = j := by omega
  simp only [named, List.getElem?_append_right bound, index]

/-- A realization extends by processing a pivot and naming all its fresh neighbors. -/
theorem realize_growth {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (regular : ∀ v, G.degree v = 4) (limit : Fintype.card W ≤ 20)
    {xs : List W} {fb : W} {k i : ℕ} {E : Edges}
    (state : Realizes G xs fb k E) (hi : i < k) :
    let B := oldNeighborIds G xs fb (named xs fb i)
    ∃ ys : List W, Realizes G (xs ++ ys) fb (k + (4 - B.card)) (growEdges E i k B) ∧
      k + (4 - B.card) ≤ 20 := by
  let B := oldNeighborIds G xs fb (named xs fb i)
  change ∃ ys : List W, Realizes G (xs ++ ys) fb (k + (4 - B.card)) (growEdges E i k B) ∧
    k + (4 - B.card) ≤ 20
  obtain ⟨ys, hxy, fresh, degree, limit'⟩ :=
    exact_growth G regular limit xs state.nodup fb (named xs fb i)
  change B.card + ys.length = 4 at degree
  have count : ys.length = 4 - B.card := by omega
  have size : (xs ++ ys).length = k + (4 - B.card) := by
    rw [List.length_append, state.length_eq, count]
  have old (j : ℕ) (hj : j < k) : named (xs ++ ys) fb j = named xs fb j :=
    named_append_old ys fb (state.length_eq.symm ▸ hj)
  refine ⟨ys, ⟨size, hxy, ?_⟩, size ▸ limit'⟩
  intro e he
  simp only [growEdges, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨first, second, hedge⟩ := state.edge e he
    exact ⟨by omega, by omega, by rwa [old e.1 first, old e.2 second]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hjB : j ∈ B := of_decide_eq_true (List.mem_filter.mp hj).2
    obtain ⟨jl, hadj⟩ := (oldNeighborIds_spec G xs fb (named xs fb i) j).mp hjB
    have jk : j < k := state.length_eq ▸ jl
    exact ⟨by change i < k + (4 - B.card); omega,
      by change j < k + (4 - B.card); omega,
      by
        change G.Adj (named (xs ++ ys) fb i) (named (xs ++ ys) fb j)
        rwa [old i hi, old j jk]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have jbound := List.mem_range.mp hj
    have jlen : j < ys.length := by omega
    have hadj := ((fresh _).mp (named_mem ys fb jlen)).1
    refine ⟨by change i < k + (4 - B.card); omega,
      by change k + j < k + (4 - B.card); omega, ?_⟩
    change G.Adj (named (xs ++ ys) fb i) (named (xs ++ ys) fb (k + j))
    rw [old i hi, ← state.length_eq, named_append_new]
    exact hadj

end W141

namespace W141

open SimpleGraph Finset

def linked (E : Edges) (i j : ℕ) : Bool :=
  E.contains (i,j) || E.contains (j,i)

def neighbors (k : ℕ) (E : Edges) (i : ℕ) : Finset ℕ :=
  (range k).filter fun j => linked E i j

theorem linked_sound {W : Type*} {G : SimpleGraph W} {xs : List W} {fb : W}
    {k : ℕ} {E : Edges} (h : Realizes G xs fb k E) {i j : ℕ} (edge : linked E i j) :
    G.Adj (named xs fb i) (named xs fb j) := by
  have alternatives : (i,j) ∈ E ∨ (j,i) ∈ E := by simpa [linked] using edge
  rcases alternatives with f | b
  · exact (h.edge _ f).2.2
  · exact (h.edge _ b).2.2.symm

theorem neighbors_sub {W : Type*} {G : SimpleGraph W} [DecidableRel G.Adj]
    {xs : List W} {fb : W} {k : ℕ} {E : Edges} (h : Realizes G xs fb k E) (i : ℕ) :
    neighbors k E i ⊆ oldNeighborIds G xs fb (named xs fb i) := by
  intro j hj
  obtain ⟨hj, edge⟩ := mem_filter.mp hj
  exact (oldNeighborIds_spec _ _ _ _ _).mpr ⟨h.length_eq.symm ▸ mem_range.mp hj, linked_sound h edge⟩

/-- A word whose consecutive pairs are recorded graph edges. Its last vertex cannot
also be adjacent to its first when neither a four-cycle nor an eight-cycle exists. -/
def witnessed (k : ℕ) (E : Edges) (i j : ℕ) (word : List ℕ) : Bool :=
  decide (word.length = 4 ∨ word.length = 8) && decide word.Nodup &&
  word.all (fun t => decide (t < k)) && decide (word.IsChain (fun a b => linked E a b = true)) &&
  decide (word.head? = some i) && decide (word.getLast? = some j)

theorem witnessed_sound {W : Type*} {G : SimpleGraph W} {xs : List W} {fb : W}
    {k : ℕ} {E : Edges} (h : Realizes G xs fb k E)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G) {i j : ℕ} {word : List ℕ}
    (hw : witnessed k E i j word) : ¬ G.Adj (named xs fb i) (named xs fb j) := by
  simp only [witnessed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨len, nodup⟩, bound⟩, chain⟩, start⟩, finish⟩ := hw
  have nonempty : word ≠ [] := by intro eq; simp [eq] at len
  have hstart : word.head nonempty = i := by
    simpa [List.head?_eq_some_head nonempty] using start
  have hend : word.getLast nonempty = j := by
    simpa [List.getLast?_eq_some_getLast nonempty] using finish
  have excluded := no_closing_edge G h4 h8 h.nodup fb word nonempty len nodup
    (fun a ha => h.length_eq.symm ▸ bound a ha) (chain.imp (fun _ _ he => linked_sound h he))
  simpa [hstart, hend] using excluded

abbrev Blockers := List (ℕ × List ℕ)

def blockedIds (blocks : Blockers) : Finset ℕ := (blocks.map Prod.fst).toFinset

def allowed (k : ℕ) (E : Edges) (i : ℕ) (blocks : Blockers) : Finset ℕ :=
  (range k).filter (fun j =>
    j ≠ i ∧ j ∉ blockedIds blocks ∧
      (linked E i j = true ∨ (neighbors k E j).card ≠ 4))

def oldChoices (k : ℕ) (E : Edges) (i : ℕ) (blocks : Blockers) : Finset (Finset ℕ) :=
  let K := neighbors k E i
  let extras := allowed k E i blocks \ K
  (extras.powerset.filter (fun S =>
    let B := K ∪ S
    B.card ≤ 4 ∧ k + (4 - B.card) ≤ 20)).image (fun S => K ∪ S)

/-- Every realization contributes one of these concrete choices. Positive neighbors,
full vertices, and certified paths suffice to make the finite set small. -/
theorem oldChoices_complete {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 4) (limit : Fintype.card W ≤ 20)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    {xs : List W} {fb : W} {k : ℕ} {E : Edges} (h : Realizes G xs fb k E)
    {i : ℕ} (hi : i < k) (blocks : Blockers)
    (verified : ∀ b ∈ blocks, witnessed k E i b.1 b.2) :
    oldNeighborIds G xs fb (named xs fb i) ∈ oldChoices k E i blocks := by
  classical
  let B := oldNeighborIds G xs fb (named xs fb i)
  let K := neighbors k E i
  have hKB : K ⊆ B := neighbors_sub h i
  have hallow : B ⊆ allowed k E i blocks := by
    intro j hj
    obtain ⟨jbound, adj⟩ := (oldNeighborIds_spec _ _ _ _ _).mp hj
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (h.length_eq ▸ jbound), ?_, ?_, ?_⟩
    · rintro rfl
      exact (G.loopless.irrefl _) adj
    · intro hb
      have hmem : j ∈ blocks.map Prod.fst := by simpa [blockedIds] using hb
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
      exact witnessed_sound h h4 h8 (verified b hb) (he.symm ▸ adj)
    · by_cases full : (neighbors k E j).card = 4
      · left
        have eq := oldNeighborIds_eq_of_four G xs h.nodup fb (named xs fb j)
          (regular _) (neighbors_sub h j) full
        have mem := (oldNeighborIds_spec G xs fb (named xs fb j) i).mpr
          ⟨h.length_eq.symm ▸ hi, adj.symm⟩
        rw [eq] at mem
        have back : linked E j i := (mem_filter.mp mem).2
        simpa [linked, Bool.or_comm] using back
      · exact Or.inr full
  have hs : B \ K ⊆ allowed k E i blocks \ K := sdiff_subset_sdiff hallow (Subset.rfl)
  have decomp : K ∪ (B \ K) = B := by ext a; simp only [mem_union, mem_sdiff]; grind
  obtain ⟨ys, _, _, hcard, hlen⟩ := exact_growth G regular limit xs h.nodup fb (named xs fb i)
  change B.card + ys.length = 4 at hcard
  rw [List.length_append, h.length_eq] at hlen
  have capacity : B.card ≤ 4 ∧ k + (4 - B.card) ≤ 20 := by omega
  refine mem_image.mpr ⟨B \ K, mem_filter.mpr ⟨mem_powerset.mpr hs, ?_⟩, decomp⟩
  change (K ∪ (B \ K)).card ≤ 4 ∧ k + (4 - (K ∪ (B \ K)).card) ≤ 20
  simpa only [decomp] using capacity

end W141

namespace W141

open Finset SimpleGraph

structure Advice where
  pivot : ℕ
  denials : List ℕ
  table : List (ℕ × ℕ)
  deriving Inhabited

def wordLen (w : ℕ) : ℕ := if 2 ^ 40 ≤ w then 8 else 4

def wordAt (w idx : ℕ) : ℕ := w / (32 ^ idx) % 32

def decodePath (w : ℕ) : List ℕ := (List.range (wordLen w)).map (wordAt w)

def firstId (w : ℕ) : ℕ := wordAt w 0

def lastId (w : ℕ) : ℕ := wordAt w (wordLen w - 1)

def Advice.blocks (r : Advice) : Blockers := r.denials.map fun w => (lastId w, decodePath w)

def cycleWitness (k : ℕ) (E : Edges) (w : ℕ) : Bool :=
  witnessed k E (firstId w) (lastId w) (decodePath w) && linked E (firstId w) (lastId w)

/-- All reachable names are below twenty. Enumerate them directly in the kernel. -/
def stateKey (B : Finset ℕ) : ℕ :=
  (List.range 20).foldl (fun acc i => if i ∈ B then acc + 2 ^ i else acc) 0

end W141

namespace W141

open SimpleGraph

/-- A certificate can reuse an already refuted state after naming its vertices
by a duplicate-free list of indices in the current state. Only recorded edges
need to be preserved. -/
theorem realizes_relabel {V : Type*} {G : SimpleGraph V} {xs : List V} {fb : V}
    {k : ℕ} {E : Edges} (r : Realizes G xs fb k E) (names : List ℕ)
    (distinct : names.Nodup) (bound : ∀ j ∈ names, j < k)
    (target : Edges)
    (edges : ∀ e ∈ target,
      e.1 < names.length ∧ e.2 < names.length ∧
      ((named names 0 e.1, named names 0 e.2) ∈ E ∨
       (named names 0 e.2, named names 0 e.1) ∈ E)) :
    Realizes G (names.map (named xs fb)) fb names.length target := by
  let f := named xs fb
  have at_index (j : ℕ) (hj : j < names.length) :
      named (names.map f) fb j = f (named names 0 j) := by
    have hmap : j < (names.map f).length := by simpa using hj
    rw [named_of_lt (names.map f) fb hmap, named_of_lt names 0 hj, List.getElem_map]
  constructor
  · simp
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro i j hi hj hij eq
    exact hij (named_injective_on_indices r.nodup fb
      (r.length_eq.symm ▸ bound i hi) (r.length_eq.symm ▸ bound j hj) eq)
  · intro e he
    obtain ⟨ha, hb, h⟩ := edges e he
    refine ⟨ha, hb, ?_⟩
    change G.Adj (named (names.map f) fb e.1) (named (names.map f) fb e.2)
    rw [at_index e.1 ha, at_index e.2 hb]
    rcases h with h | h
    · exact (r.edge _ h).2.2
    · exact (r.edge _ h).2.2.symm

end W141

namespace W141

open SimpleGraph Finset

/-- One numerically named representative of a graph-extension state. Each transition
contains a mask of old neighbors, an action code, and a relabeling word. Odd action
codes witness a cycle. Even action codes reference a preceding representative. -/
structure QuotientRow where
  order : ℕ
  edges : Edges
  pivot : ℕ
  denials : List ℕ
  transitions : List (ℕ × ℕ × ℕ)
  deriving Inhabited

def QuotientRow.blocks (r : QuotientRow) : Blockers :=
  r.denials.map fun w => (lastId w, decodePath w)

def relabelNames (n code : ℕ) : List ℕ :=
  if code = 0 then List.range n else (List.range n).map (wordAt code)

@[simp] theorem relabelNames_length (n code : ℕ) : (relabelNames n code).length = n := by
  unfold relabelNames
  split <;> simp

def copyOK (k : ℕ) (E : Edges) (child : QuotientRow) (code : ℕ) : Bool :=
  let names := relabelNames child.order code
  decide names.Nodup && names.all (fun x => decide (x < k)) &&
  child.edges.all (fun e => decide (e.1 < child.order ∧ e.2 < child.order) &&
    linked E (named names 0 e.1) (named names 0 e.2))

theorem copyOK_sound {V : Type*} {G : SimpleGraph V} {xs : List V} {fb : V}
    {k : ℕ} {E : Edges} (r : Realizes G xs fb k E) (child : QuotientRow) (code : ℕ)
    (cert : copyOK k E child code) :
    ∃ ys, Realizes G ys fb child.order child.edges := by
  let names := relabelNames child.order code
  change ((decide names.Nodup && names.all (fun x => decide (x < k))) &&
    child.edges.all (fun e => decide (e.1 < child.order ∧ e.2 < child.order) &&
      linked E (named names 0 e.1) (named names 0 e.2))) = true at cert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at cert
  obtain ⟨⟨distinct, bounds⟩, allEdges⟩ := cert
  have size : names.length = child.order := relabelNames_length _ _
  refine ⟨names.map (named xs fb), ?_⟩
  rw [← size]
  refine realizes_relabel r names distinct bounds child.edges ?_
  intro e he
  obtain ⟨⟨hu, hv⟩, edge⟩ := allEdges e he
  exact ⟨size.symm ▸ hu, size.symm ▸ hv, by simpa [linked] using edge⟩

def actionOK (db : ℕ → QuotientRow) (idx : ℕ) (row : QuotientRow) (B : Finset ℕ) : Bool :=
  let action := ((row.transitions.find? (fun a => a.1 == stateKey B)).map Prod.snd).getD (1,0)
  let k := row.order + (4 - B.card)
  let E := growEdges row.edges row.pivot row.order B
  if action.1 % 2 = 1 then cycleWitness k E (action.1 / 2)
  else decide (action.1 / 2 < idx) && copyOK k E (db (action.1 / 2)) action.2

def quotientOK (db : ℕ → QuotientRow) (idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < r.order) &&
    r.blocks.all (fun b => witnessed r.order r.edges r.pivot b.1 b.2) &&
    decide (∀ B ∈ oldChoices r.order r.edges r.pivot r.blocks, actionOK db idx r B = true)

theorem quotient_sound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 4) (limit : Fintype.card V ≤ 20)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (db : ℕ → QuotientRow) (total : ℕ) (allGood : ∀ i : Fin total, quotientOK db i = true)
    (fb : V) : ∀ idx < total, ∀ xs,
      Realizes G xs fb (db idx).order (db idx).edges → False := by
  intro idx
  refine Nat.strong_induction_on idx ?_
  intro idx ih hi xs state
  let r := db idx
  have ok := allGood ⟨idx, hi⟩
  change ((decide (r.pivot < r.order) &&
      r.blocks.all (fun b => witnessed r.order r.edges r.pivot b.1 b.2)) &&
      decide (∀ B ∈ oldChoices r.order r.edges r.pivot r.blocks, actionOK db idx r B = true)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨hp, hblocks⟩, choices⟩ := ok
  let B := oldNeighborIds G xs fb (named xs fb r.pivot)
  have mem : B ∈ oldChoices r.order r.edges r.pivot r.blocks :=
    oldChoices_complete G hd limit h4 h8 state hp r.blocks hblocks
  have checked := choices B mem
  obtain ⟨ys, grown, _⟩ := realize_growth G hd limit state hp
  change Realizes G (xs ++ ys) fb (r.order + (4 - B.card))
    (growEdges r.edges r.pivot r.order B) at grown
  let a : ℕ × ℕ :=
    ((r.transitions.find? (fun t => t.1 == stateKey B)).map Prod.snd).getD (1, 0)
  let k := r.order + (4 - B.card)
  let edges := growEdges r.edges r.pivot r.order B
  change (if a.1 % 2 = 1 then cycleWitness k edges (a.1 / 2)
    else decide (a.1 / 2 < idx) && copyOK k edges (db (a.1 / 2)) a.2) = true at checked
  by_cases odd : a.1 % 2 = 1
  · rw [if_pos odd] at checked
    simp only [cycleWitness, Bool.and_eq_true] at checked
    exact witnessed_sound grown h4 h8 checked.1 (linked_sound grown checked.2)
  · rw [if_neg odd] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨less, copy⟩ := checked
    have earlier := of_decide_eq_true less
    obtain ⟨zs, sub⟩ := copyOK_sound grown _ _ copy
    exact ih _ earlier (lt_trans earlier hi) zs sub

theorem completeOfQuotient (db : ℕ → QuotientRow) (total root : ℕ)
    (within : root < total) (unitOrder : (db root).order = 1) (empty : (db root).edges = [])
    (checked : ∀ i : Fin total, quotientOK db i = true) :
    OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := by
  intro V G _ _ _ hd h4 lower upper
  by_contra h8
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have rootState : Realizes G [v] v (db root).order (db root).edges := by
    rw [unitOrder, empty]
    exact ⟨rfl, by simp, by simp⟩
  exact quotient_sound G hd upper h4 h8 db total checked v root within [v] rootState

end W141

namespace W141


private def cardRow0 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,12),(11,15),(11,16),(11,17),(12,18),(12,19)], 6, [1376540562470,1410900300838,1445260039206,1550486737958,1584846476326], [(32930,461133,0),(65698,461133,0),(131234,461133,0),(262306,461133,0),(524450,461133,0),(98338,3253647444301,0),(163874,3253647444301,0),(294946,3253647444301,0),(557090,3253647444301,0),(196642,3322366921037,0),(327714,3322366921037,0),(589858,3322366921037,0),(393250,3391086397773,0),(655394,3391086397773,0),(786466,1204557,0),(98434,3253664549325,0),(163970,3253664549325,0),(295042,3253664549325,0),(557186,3253664549325,0),(196738,3322384026061,0),(327810,3322384026061,0),(589954,3322384026061,0),(393346,3391103502797,0),(655490,3391103502797,0),(786562,3461953358285,0),(229378,1072077,0),(360450,1072077,0),(622594,1072077,0),(425986,1137613,0),(688130,1137613,0),(819202,1270925,0),(458754,1137677,0),(720898,1137677,0),(851970,1270925,0),(917506,1270925,0)]⟩

private def cardRow1 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(11,12),(11,15),(15,16),(15,17),(15,18)], 6, [1283527409702,1376540529702,1410900268070,1445260006438,1550596805670,1584956544038,1665745944614,1700105682982,1734465421350], [(4226,3047489014221,0)]⟩

private def cardRow2 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(11,12),(11,15)], 15, [1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655,1550583895407,1584943633775], [(2048,2,0)]⟩

private def cardRow3 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,12),(8,12),(11,15),(11,16),(11,17),(12,18)], 13, [1284465757325,1306924253325,1341283991693,1387443260557,1411177873549,1445537611917,1731142356109], [(49168,4,720214411954966713479523),(81936,4,720214411954965673292131),(147472,4,720214411954931347108195),(98320,1072091,0),(163856,1137627,0),(196624,1137691,0),(114704,1072091,0),(180240,1137627,0),(213008,1137691,0),(229392,1072091,0)]⟩

private def cardRow4 : QuotientRow :=
  ⟨18, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,15),(11,16),(11,17)], 12, [430188,462956,502892,535660,568428], [(40,0,0),(72,0,775628046757751184265412970528),(136,0,775628046757751184231086786592),(264,0,775628046757747697821482583104),(520,0,775628046757747697820442395712),(1032,0,775628046757747697786116211776),(104,395609,0),(168,461145,0),(296,6,0),(552,6,22960502872239943042925168672),(1064,6,22960502872238818242529953824),(200,461209,0),(328,6,22960502872239977126745442336),(584,6,22960502872239943041884981280),(1096,6,22960502872238818241489766432),(392,6,22960502872239977092419258400),(648,6,22960502872239943007558797344),(1160,6,22960502872238818207163582496),(776,594457,0),(1288,659993,0),(1544,660057,0),(232,395609,0),(360,395609,0),(616,395609,0),(1128,395609,0),(424,461145,0),(680,461145,0),(1192,461145,0),(808,594457,0),(1320,659993,0),(1576,660057,0),(456,461209,0),(712,461209,0),(1224,461209,0),(840,594457,0),(1352,659993,0),(1608,660057,0),(904,594457,0),(1416,659993,0),(1672,660057,0),(1800,594457,0)]⟩

private def cardRow5 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(11,15),(11,16)], 12, [175212,1376538242156,1410897980524,1445257718892,430188,462956,502892,535660], [(8,0,653151847529339935783706003488),(72,6,9063636110249665134669607267),(136,6,7825696070964285959282110819),(200,461209,0)]⟩

private def cardRow6 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16),(15,17),(15,18),(15,19)], 16, [396656,572784,605552,638320,1272388366704,1306748105072,1341107843440,1376541323632,1410901062000,1445260800368], []⟩

private def cardRow7 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16),(13,15),(15,17),(15,18)], 12, [462956,535660,441708,572780,605548,1272388697452,1306748435820,1341108174188,1376541654380,1410901392748,1445261131116], []⟩

private def cardRow8 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16),(15,16),(15,17),(15,18)], 16, [572784,605552,404976,1272387612144,1306747350512,1341107088880,1376540569072,1410900307440,1445260045808,1550486744560,1584846482928], []⟩

private def cardRow9 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16)], 15, [1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655], [(2048,12,0),(10240,14,0),(18432,14,22960501728541844557793429536),(67584,16,0),(26624,926559,0),(75776,3322968810335,0),(83968,3322968810399,0),(92160,926559,0)]⟩

private def cardRow10 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(8,11),(11,15)], 12, [175212,1306746170476,1341105908844,273516,1410897980524,1445257718892,430188,462956,502892], [(8,6,19286615084246089315427387424)]⟩

private def cardRow11 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(5,15),(5,16),(6,17),(6,18),(6,19),(8,11),(11,12)], 7, [496679,529447,563239,596007,628775,1515427266599,1376540529703,1410900268071,1445260006439], []⟩

private def cardRow12 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(5,15),(5,16),(6,7),(6,17),(6,18),(8,11),(11,12)], 7, [496679,529447,563239,596007,1386305553607,1523744507079,1550595556551,1584955294919,1411176891591,1445536629959], []⟩

private def cardRow13 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(5,15),(5,16),(8,11),(11,12)], 6, [1376540529702,1410900268070,1445260006438,1515427266598,1550596805670,1584956544038,496678,529446], [(2,22,0),(130,24,0)]⟩

private def cardRow14 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(8,11),(11,12)], 5, [1306748105061,1341107843429,1376541323621,1410901061989,1445260800357,396645,1550583931237,1584943669605], [(2050,26,0)]⟩

private def cardRow15 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14)], 11, [430187,462955], [(8,8,0),(40,10,0),(72,10,19926519232773907521046560),(136,10,19926519232773873194862624),(264,10,19926519229287463590659136),(520,10,19926519229287462550471744),(1032,10,19926519229287428224287808),(4104,18,0),(104,395607,0),(168,461143,0),(296,20,0),(552,20,583706118905756905474080),(1064,20,583706117780956510259232),(4136,4,0),(200,461207,0),(328,20,583706118939840725747744),(584,20,583706118905755865286688),(1096,20,583706117780955470071840),(4168,4,583706118939840725747744),(392,20,583706118939806399563808),(648,20,583706118905721539102752),(1160,20,583706117780921143887904),(4232,4,583706118939806399563808),(776,594455,0),(1288,659991,0),(4360,4,583706115453396795360320),(1544,660055,0),(4616,4,583706115453395755172928),(5128,4,583706115453361428988992),(232,395607,0),(360,395607,0),(616,395607,0),(1128,395607,0),(4200,395607,0),(424,461143,0),(680,461143,0),(1192,461143,0),(4264,461143,0),(808,594455,0),(1320,659991,0),(4392,28,0),(1576,660055,0),(4648,28,17022140961399479830560),(5160,28,17022139836599084615712),(456,461207,0),(712,461207,0),(1224,461207,0),(4296,461207,0),(840,594455,0),(1352,659991,0),(4424,28,17022140995483300104224),(1608,660055,0),(4680,28,17022140961398439643168),(5192,28,17022139836598044428320),(904,594455,0),(1416,659991,0),(4488,28,17022140995448973920288),(1672,660055,0),(4744,28,17022140961364113459232),(5256,28,17022139836563718244384),(1800,594455,0),(4872,594455,0),(5384,659991,0),(5640,660055,0)]⟩

private def cardRow16 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(3,11)], 4, [164868,197636,231428,264196,297988,330756,363524], [(1,30,9710101289362631200864)]⟩

private def cardRow17 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12),(5,6),(5,13),(5,14),(6,15),(6,16),(9,10),(9,17),(9,18)], 10, [364650,397418,566378,599146,1342210968874,1376570707242,1551590624554,1585950362922,1621383843114,1655743581482], []⟩

private def cardRow18 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12),(5,6),(5,13),(5,14),(6,15),(6,16)], 9, [364649,397417,1551592591465,1585952329833,1621385810025,1655745548393], [(8,32,705425050297470979),(136,32,667918509650776067),(264,32,667953694022864899),(1032,34,0),(392,528851,0),(1160,2892928979411,0),(1288,2892928979475,0),(1416,528851,0)]⟩

private def cardRow19 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12),(5,6),(5,13),(5,14)], 6, [231462,264230,1412104783014,1446464521382,1481864447142,1516224185510,431142,463910], [(34,36,0)]⟩

private def cardRow20 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12)], 5, [231461,264229], [(2,32,556660991830689793),(66,38,0),(514,32,519365557416527873),(1026,32,519400741788616705),(2050,32,519435925120518145),(4098,32,519471109492606977),(578,2824209566091,0),(1090,2892929042827,0),(2114,2963728894347,0),(4162,3032448371083,0),(1538,662091,0),(2562,32,481084960583878657),(4610,32,482210860490721281),(3074,32,481120144955967489),(5122,32,482246044862810113),(6146,795339,0),(1602,2824209566091,0),(2626,2824209566091,0),(4674,2824209566091,0),(3138,2892929042827,0),(5186,2892929042827,0),(6210,2963728894347,0),(3586,662091,0),(5634,662091,0),(6658,795339,0),(7170,795339,0)]⟩

private def cardRow21 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10)], 4, [164868,197636,231428,264196,297988,330756], [(9,40,0)]⟩

private def cardRow22 : QuotientRow :=
  ⟨9, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8)], 3, [164867,197635,231427,264195], [(1,32,0),(17,42,0)]⟩

private def cardRow23 : QuotientRow :=
  ⟨7, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6)], 2, [98338,131106,164866,197634], [(3,44,0)]⟩

private def cardRow24 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,11),(3,12),(3,13),(4,14),(4,15),(4,16),(5,17),(5,18),(5,19),(6,8),(6,11),(6,14)], 7, [562215,594983,627751,268327,366631,464935,1619206182951,1653565921319,1410901415975,1445261154343], []⟩

private def cardRow25 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,11),(3,12),(3,13),(4,14),(4,15),(4,16),(5,17),(5,18),(5,19)], 6, [562214,594982,627750], [(898,594445,0),(1410,659981,0),(2434,46,12084845761),(4482,46,13158587585),(8578,46,14232329409),(16770,46,15306071233),(33154,46,16379813057),(65922,46,17453554881),(1666,660045,0),(2690,46,12118400193),(4738,46,13192142017),(8834,46,14265883841),(17026,46,15339625665),(33410,46,16413367489),(66178,46,17487109313),(3202,46,12151954625),(5250,46,13225696449),(9346,46,14299438273),(17538,46,15373180097),(33922,46,16446921921),(66690,46,17520663745),(6274,793293,0),(10370,858829,0),(18562,46,15406734529),(34946,46,16480476353),(67714,46,17554218177),(12418,858893,0),(20610,46,15440288961),(36994,46,16514030785),(69762,46,17587772609),(24706,46,15473843393),(41090,46,16547585217),(73858,46,17621327041),(49282,992141,0),(82050,1057677,0),(98434,1057741,0),(1794,594445,0),(2818,594445,0),(4866,594445,0),(8962,594445,0),(17154,594445,0),(33538,594445,0),(66306,594445,0),(3330,659981,0),(5378,659981,0),(9474,659981,0),(17666,659981,0),(34050,659981,0),(66818,659981,0),(6402,793293,0),(10498,858829,0),(18690,48,0),(35074,48,775628010159410942026702751776),(67842,48,775626802414182948114939349024),(12546,858893,0),(20738,48,775628046756634291558865274912),(37122,48,775628010158294049319114868768),(69890,48,775626802413066055407351466016),(24834,48,775628046719776832208465135648),(41218,48,775628010121436589968714729504),(73986,48,775626802376208596056951326752),(49410,992141,0),(82178,1057677,0),(98562,1057741,0),(3586,660045,0),(5634,660045,0),(9730,660045,0),(17922,660045,0),(34306,660045,0),(67074,660045,0),(6658,793293,0),(10754,858829,0),(18946,48,775628046757751150181592696864),(35330,48,775628010159410907941842290720),(68098,48,775626802414182914030078887968),(12802,858893,0),(20994,48,775628046756634257474004813856),(37378,48,775628010158294015234254407712),(70146,48,775626802413066021322491004960),(25090,48,775628046719776798123604674592),(41474,48,775628010121436555883854268448),(74242,48,775626802376208561972090865696),(49666,992141,0),(82434,1057677,0),(98818,1057741,0),(7170,793293,0),(11266,858829,0),(19458,48,775628046757750025381197482016),(35842,48,775628010159409783141447075872),(68610,48,775626802414181789229683673120),(13314,858893,0),(21506,48,775628046756633132673609599008),(37890,48,775628010158292890433859192864),(70658,48,775626802413064896522095790112),(25602,48,775628046719775673323209459744),(41986,48,775628010121435431083459053600),(74754,48,775626802376207437171695650848),(50178,992141,0),(82946,1057677,0),(99330,1057741,0),(14338,793293,0),(22530,793293,0),(38914,793293,0),(71682,793293,0),(26626,858829,0),(43010,858829,0),(75778,858829,0),(51202,992141,0),(83970,1057677,0),(100354,1057741,0),(28674,858893,0),(45058,858893,0),(77826,858893,0),(53250,992141,0),(86018,1057677,0),(102402,1057741,0),(57346,992141,0),(90114,1057677,0),(106498,1057741,0),(114690,992141,0)]⟩

private def cardRow26 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,11),(3,12),(3,13),(4,14),(4,15),(4,16),(5,8),(5,17),(5,18)], 6, [267302,1480692339750,1515052078118,1549411816486,1584845296678,1619205035046,1653564773414,562214,594982], [(642,46,20708334785),(1154,46,20741889217),(1538,660045,0),(1666,660045,0)]⟩

private def cardRow27 : QuotientRow :=
  ⟨18, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,11),(3,12),(3,13),(4,14),(4,15),(4,16),(5,8),(5,11),(5,17)], 6, [267302,1410900268070,1445260006438,365606,1515052078118,1549411816486,1584846443558,1619206181926,1653565920294,562214], [(130,46,21010324673)]⟩

private def cardRow28 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,11),(3,12),(3,13),(4,14),(4,15),(4,16),(5,8),(5,11),(5,14)], 6, [267302,1410901414950,1445261153318,365606,1515054371878,1549414110246,463910,1619206181926,1653565920294], [(2,48,775628046757751184265412970528),(130,46,19903028417)]⟩

private def cardRow29 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,11),(3,12),(3,13),(4,14),(4,15),(4,16)], 5, [], [(2,50,0),(66,46,19905124513),(130,46,19904076961),(258,52,0),(514,52,22960502872239943042925168672),(1026,52,22960502872238818242529953824),(2050,52,22960502757996148332022533152),(4098,52,22960502757996114247162072096),(8194,52,22960502757994989446766857248),(16386,52,22956759101970339972150005792),(32770,52,22956759101970305887289544736),(65538,52,22956759101969181086894329888),(194,461195,0),(322,46,18529392801),(578,46,18562947233),(1090,46,18596501665),(2114,46,18630056097),(4162,46,18663610529),(8258,46,18697164961),(16450,46,18730719393),(32834,46,18764273825),(65602,46,18797828257),(386,46,18528345249),(642,46,18561899681),(1154,46,18595454113),(2178,46,18629008545),(4226,46,18662562977),(8322,46,18696117409),(16514,46,18729671841),(32898,46,18763226273),(65666,46,18796780705),(770,594443,0),(1282,659979,0),(2306,54,0),(4354,54,677582163986239472013510688),(8450,54,677582127128780121613371424),(16642,54,673838623321152615491962912),(33026,54,673838622204259907904079904),(65794,54,673838585346800557503940640),(1538,660043,0),(2562,54,677582165103098094740932640),(4610,54,677582163986205387153049632),(8706,54,677582127128746036752910368),(16898,54,673838623321118530631501856),(33282,54,673838622204225823043618848),(66050,54,673838585346766472643479584),(3074,54,677582165101973294345717792),(5122,54,677582163985080586757834784),(9218,54,677582127127621236357695520),(17410,54,673838623319993730236287008),(33794,54,673838622203101022648404000),(66562,54,673838585345641672248264736),(6146,793291,0),(10242,858827,0),(18434,54,670094967295344255619435552),(34818,54,670094966178451548031552544),(67586,54,670094929320992197631413280),(12290,858891,0),(20482,54,670094967295310170758974496),(36866,54,670094966178417463171091488),(69634,54,670094929320958112770952224),(24578,54,670094967294185370363759648),(40962,54,670094966177292662775876640),(73730,54,670094929319833312375737376),(49154,992139,0),(81922,1057675,0),(98306,1057739,0),(450,461195,0),(706,461195,0),(1218,461195,0),(2242,461195,0),(4290,461195,0),(8386,461195,0),(16578,461195,0),(32962,461195,0),(65730,461195,0),(834,594443,0),(1346,659979,0),(2370,46,12086941857),(4418,46,13160683681),(8514,46,14234425505),(16706,46,15308167329),(33090,46,16381909153),(65858,46,17455650977),(1602,660043,0),(2626,46,12120496289),(4674,46,13194238113),(8770,46,14267979937),(16962,46,15341721761),(33346,46,16415463585),(66114,46,17489205409),(3138,46,12154050721),(5186,46,13227792545),(9282,46,14301534369),(17474,46,15375276193),(33858,46,16449018017),(66626,46,17522759841),(6210,793291,0),(10306,858827,0),(18498,46,15408830625),(34882,46,16482572449),(67650,46,17556314273),(12354,858891,0),(20546,46,15442385057),(36930,46,16516126881),(69698,46,17589868705),(24642,46,15475939489),(41026,46,16549681313),(73794,46,17623423137),(49218,992139,0),(81986,1057675,0),(98370,1057739,0),(898,594443,0),(1410,659979,0),(2434,46,12085894305),(4482,46,13159636129),(8578,46,14233377953),(16770,46,15307119777),(33154,46,16380861601),(65922,46,17454603425),(1666,660043,0),(2690,46,12119448737),(4738,46,13193190561),(8834,46,14266932385),(17026,46,15340674209),(33410,46,16414416033),(66178,46,17488157857),(3202,46,12153003169),(5250,46,13226744993),(9346,46,14300486817),(17538,46,15374228641),(33922,46,16447970465),(66690,46,17521712289),(6274,793291,0),(10370,858827,0),(18562,46,15407783073),(34946,46,16481524897),(67714,46,17555266721),(12418,858891,0),(20610,46,15441337505),(36994,46,16515079329),(69762,46,17588821153),(24706,46,15474891937),(41090,46,16548633761),(73858,46,17622375585),(49282,992139,0),(82050,1057675,0),(98434,1057739,0),(1794,594443,0),(2818,594443,0),(4866,594443,0),(8962,594443,0),(17154,594443,0),(33538,594443,0),(66306,594443,0),(3330,659979,0),(5378,659979,0),(9474,659979,0),(17666,659979,0),(34050,659979,0),(66818,659979,0),(6402,793291,0),(10498,858827,0),(18690,56,0),(35074,56,19889920892531668810827808),(67842,56,18682175664537757047425056),(12546,858891,0),(20738,56,19926518115881200973350944),(37122,56,19889919775638961222944800),(69890,56,18682174547645049459542048),(24834,56,19926481258421850573211680),(41218,56,19889882918179610822805536),(73986,56,18682137690185699059402784),(49410,992139,0),(82178,1057675,0),(98562,1057739,0),(3586,660043,0),(5634,660043,0),(9730,660043,0),(17922,660043,0),(34306,660043,0),(67074,660043,0),(6658,793291,0),(10754,858827,0),(18946,56,19926519232739823700772896),(35330,56,19889920892497583950366752),(68098,56,18682175664503672186964000),(12802,858891,0),(20994,56,19926518115847116112889888),(37378,56,19889919775604876362483744),(70146,56,18682174547610964599080992),(25090,56,19926481258387765712750624),(41474,56,19889882918145525962344480),(74242,56,18682137690151614198941728),(49666,992139,0),(82434,1057675,0),(98818,1057739,0),(7170,793291,0),(11266,858827,0),(19458,56,19926519231615023305558048),(35842,56,19889920891372783555151904),(68610,56,18682175663378871791749152),(13314,858891,0),(21506,56,19926518114722315717675040),(37890,56,19889919774480075967268896),(70658,56,18682174546486164203866144),(25602,56,19926481257262965317535776),(41986,56,19889882917020725567129632),(74754,56,18682137689026813803726880),(50178,992139,0),(82946,1057675,0),(99330,1057739,0),(14338,793291,0),(22530,793291,0),(38914,793291,0),(71682,793291,0),(26626,858827,0),(43010,858827,0),(75778,858827,0),(51202,992139,0),(83970,1057675,0),(100354,1057739,0),(28674,858891,0),(45058,858891,0),(77826,858891,0),(53250,992139,0),(86018,1057675,0),(102402,1057739,0),(57346,992139,0),(90114,1057675,0),(106498,1057739,0),(114690,992139,0)]⟩

private def cardRow30 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,11),(3,12),(3,13)], 4, [164868,197636,230404,264196,296964,329732,363524,396292,429060], [(1,58,0)]⟩

private def cardRow31 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10)], 3, [164867,197635,230403,264195,296963,329731], [(1,60,0),(17,46,13256134752)]⟩

private def cardRow32 : QuotientRow :=
  ⟨8, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7)], 2, [164866,197634,230402], [(1,62,0),(9,46,9936342080),(17,46,9935294528),(25,262341,0)]⟩

private def cardRow33 : QuotientRow :=
  ⟨5, [(0,1),(0,2),(0,3),(0,4)], 1, [], [(1,64,0),(5,46,0),(9,46,6614486048),(17,46,6613438496),(13,196739,0),(21,262275,0),(25,262339,0),(29,196739,0)]⟩

private def cardRow34 : QuotientRow :=
  ⟨1, [], 0, [], [(0,66,0)]⟩

private def representatives : Array QuotientRow := #[
cardRow0, cardRow1, cardRow2, cardRow3, cardRow4, cardRow5, cardRow6, cardRow7, cardRow8, cardRow9, cardRow10, cardRow11, cardRow12, cardRow13, cardRow14, cardRow15, cardRow16, cardRow17, cardRow18, cardRow19, cardRow20, cardRow21, cardRow22, cardRow23, cardRow24, cardRow25, cardRow26, cardRow27, cardRow28, cardRow29, cardRow30, cardRow31, cardRow32, cardRow33, cardRow34
]

private def representative (i : ℕ) := representatives.getD i default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow0 : quotientOK representative 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow1 : quotientOK representative 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow2 : quotientOK representative 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow3 : quotientOK representative 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow4 : quotientOK representative 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow5 : quotientOK representative 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow6 : quotientOK representative 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow7 : quotientOK representative 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow8 : quotientOK representative 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow9 : quotientOK representative 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow10 : quotientOK representative 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow11 : quotientOK representative 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow12 : quotientOK representative 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow13 : quotientOK representative 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow14 : quotientOK representative 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow15 : quotientOK representative 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow16 : quotientOK representative 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow17 : quotientOK representative 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow18 : quotientOK representative 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow19 : quotientOK representative 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow20 : quotientOK representative 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow21 : quotientOK representative 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow22 : quotientOK representative 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow23 : quotientOK representative 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow24 : quotientOK representative 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow25 : quotientOK representative 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow26 : quotientOK representative 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow27 : quotientOK representative 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow28 : quotientOK representative 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow29 : quotientOK representative 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow30 : quotientOK representative 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow31 : quotientOK representative 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow32 : quotientOK representative 32 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow33 : quotientOK representative 33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow34 : quotientOK representative 34 = true := by decide +kernel

private theorem checkedRows (i : Fin 35) : quotientOK representative i = true := by
  fin_cases i
  · exact checkedRow0
  · exact checkedRow1
  · exact checkedRow2
  · exact checkedRow3
  · exact checkedRow4
  · exact checkedRow5
  · exact checkedRow6
  · exact checkedRow7
  · exact checkedRow8
  · exact checkedRow9
  · exact checkedRow10
  · exact checkedRow11
  · exact checkedRow12
  · exact checkedRow13
  · exact checkedRow14
  · exact checkedRow15
  · exact checkedRow16
  · exact checkedRow17
  · exact checkedRow18
  · exact checkedRow19
  · exact checkedRow20
  · exact checkedRow21
  · exact checkedRow22
  · exact checkedRow23
  · exact checkedRow24
  · exact checkedRow25
  · exact checkedRow26
  · exact checkedRow27
  · exact checkedRow28
  · exact checkedRow29
  · exact checkedRow30
  · exact checkedRow31
  · exact checkedRow32
  · exact checkedRow33
  · exact checkedRow34

theorem finiteCase : OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 :=
  completeOfQuotient representative 35 34 (by decide) rfl rfl checkedRows

end W141

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := W141.finiteCase
