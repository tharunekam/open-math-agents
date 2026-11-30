import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3

/-!
# Generic counting support for the W08 geometric aggregate budgets

UNCOMPILED until this exact module and its explicit guards pass the hosted
Lean kernel check with actual axiom reports. These are source extractions of
existing generic counting helpers, not newly claimed combinatorial results.

All project source is from tharunekam/open-math-agents, pinned at
9022c04362ddea54f83818720ab39cf3251986c7.

The OMA.FanCount block below is preserved verbatim from lines 26--637 of
proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H1.lean,
Git blob 539af7db7a44feb966eea5d1717522efa1acd6d1. Credit: @bnb9001;
reused refined-count code by @ivillar (#4882), @Genbox (#1550),
Marcus Buffett (#4926), and @lettucrisp (#25886).

The OMA.DenseManyDef block is preserved verbatim from lines 25--53 of
reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.lean,
Git blob 98306d185dc797a0fac07be916e03aae12e897a7, with the same credits.

Their only project import is the original R3 reduction
reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean,
Git blob c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3. Its own project import
is the original R1 reduction. No complete proof module, OMA.solution,
one-dense hypothesis, or catalogue obligation is imported or asserted.

The original signatures and predicates are retained. In particular, the fan
count is a count of external-apex/four-set incidences, and the deficit is the
ordered-pair deficit. See W08CountSupport-notes.md for the integration boundary.
-/

-- BEGIN EXACT FANCOUNT SOURCE BLOCK
namespace OMA.FanCount
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- A fan four-cycle at `a` in terms of a colouring of triangles. -/
def cycC (c : Finset α → ℝ) (a : α) (Q : Finset α) : Prop :=
  ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α, Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
    c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r

/-- Degree count: at most four pairs of a four-set complete `a` to triangles of one colour. -/
lemma class_le_four (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) (r : ℝ) :
    ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).card ≤ 4 := by
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have dbl := exchange Q ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)) (fun u e => u ∈ e)
  have rhs : ∀ e ∈ (Q.powersetCard 2).filter (fun e => c (insert a e) = r),
      (Q.filter (fun u => u ∈ e)).card = 2 := by
    intro e he
    obtain ⟨eQ, e2⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    have : Q.filter (fun u => u ∈ e) = e := by
      ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨eQ h, h⟩⟩
    rw [this, e2]
  have lhs : ∀ u ∈ Q, (((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).filter
      (fun e => u ∈ e)).card ≤ 2 := by
    intro u hu
    have uX : u ∈ X := erase_subset a X (QX hu)
    have au : a ≠ u := fun h => by rw [← h] at hu; exact notMem_erase a X (QX hu)
    have B2 : ({a, u} : Finset α).card = 2 := card_pair au
    have BX : ({a, u} : Finset α) ⊆ X := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [mem_singleton.mp hx]; exact uX
    have fib := edge_fiber X {a, u} c r B2 (edges _ BX B2 r)
    refine le_trans (card_le_card_of_injOn (fun e => insert a e) ?_ ?_) fib
    · intro e he
      obtain ⟨he, ue⟩ := mem_filter.mp he
      obtain ⟨he, col⟩ := mem_filter.mp he
      obtain ⟨eQ, e2⟩ := mem_powersetCard.mp he
      have ae : a ∉ e := fun h => notMem_erase a X (QX (eQ h))
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, col⟩
      · exact insert_subset ha (eQ.trans (QX.trans (erase_subset a X)))
      · rw [card_insert_of_notMem ae, e2]
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · rw [mem_singleton.mp hx]; exact mem_insert_of_mem ue
    · intro e he e' he' h
      have ae : a ∉ e := fun k => notMem_erase a X
        (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he).1).1).1 k))
      have ae' : a ∉ e' := fun k => notMem_erase a X
        (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he').1).1).1 k))
      have h' : insert a e = insert a e' := h
      rw [← erase_insert ae, h', erase_insert ae']
  have := sum_le_sum lhs
  rw [dbl, sum_congr rfl rhs, sum_const, smul_eq_mul, sum_const, smul_eq_mul, Q4] at this
  omega

/-- Only one colour class can have four of the six pairs of a four-set, so the pairs lying in a
class of size at least four number at most four. -/
lemma big_le_four (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) :
    ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)).card ≤ 4 := by
  have Q4 := (mem_powersetCard.mp hQ).2
  by_cases h : ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)) = ∅
  · rw [h, card_empty]; omega
  obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨-, h4₀⟩ := mem_filter.mp he₀
  have sub : ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)) ⊆
      (Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀)) := by
    intro e he
    obtain ⟨heQ, h4⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨heQ, ?_⟩
    by_contra hne
    have empty : ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e))) ∩
        ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀))) = ∅ := by
      ext x
      simp only [mem_inter, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
      exact hne (h1.symm.trans h2)
    have u := card_union_add_card_inter
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e)))
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀)))
    rw [empty, card_empty] at u
    have le := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e))) ∪
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀))) ⊆ Q.powersetCard 2)
    rw [card_powersetCard, Q4] at le
    have : Nat.choose 4 2 = 6 := by decide
    omega
  exact (card_le_card sub).trans (class_le_four X c edges ha hQ _)

/-- The second triangle of an edge-disjoint pair is recovered from the first and the union. -/
lemma recover {w q : Finset α} {a : α} (wq : w ∩ q = {a}) (aq : a ∈ q) :
    q = insert a (((w ∪ q).erase a) \ w) := by
  ext z
  simp only [mem_insert, mem_sdiff, mem_erase, mem_union]
  constructor
  · intro hz
    by_cases za : z = a
    · exact Or.inl za
    · refine Or.inr ⟨⟨za, Or.inr hz⟩, fun zw => za ?_⟩
      have : z ∈ w ∩ q := mem_inter.mpr ⟨zw, hz⟩
      rw [wq] at this
      exact mem_singleton.mp this
  · rintro (rfl | ⟨⟨-, zw | zq⟩, nw⟩)
    · exact aq
    · exact absurd zw nw
    · exact zq

/-- Three distinct triangles of one colour never share an edge. -/
lemma no_three (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a u : α} (ua : u ≠ a) {t₁ t₂ t₃ : Finset α} (h1 : t₁ ∈ X.powersetCard 3)
    (h2 : t₂ ∈ X.powersetCard 3) (h3 : t₃ ∈ X.powersetCard 3)
    (a1 : a ∈ t₁) (u1 : u ∈ t₁) (a2 : a ∈ t₂) (u2 : u ∈ t₂) (a3 : a ∈ t₃) (u3 : u ∈ t₃)
    (c2 : c t₂ = c t₁) (c3 : c t₃ = c t₁) (n12 : t₁ ≠ t₂) (n13 : t₁ ≠ t₃) (n23 : t₂ ≠ t₃) :
    False := by
  have B2 : ({a, u} : Finset α).card = 2 := card_pair (Ne.symm ua)
  have psub (t : Finset α) (at_ : a ∈ t) (ut : u ∈ t) : ({a, u} : Finset α) ⊆ t := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact at_
    · rw [mem_singleton.mp hz]; exact ut
  have BX : ({a, u} : Finset α) ⊆ X := (psub t₁ a1 u1).trans (mem_powersetCard.mp h1).1
  have fib := edge_fiber X {a, u} c (c t₁) B2 (edges _ BX B2 _)
  have sub : ({t₁, t₂, t₃} : Finset (Finset α)) ⊆
      ((X.powersetCard 3).filter (({a, u} : Finset α) ⊆ ·)).filter (fun T => c T = c t₁) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1, psub _ a1 u1⟩, rfl⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h2, psub _ a2 u2⟩, c2⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3, psub _ a3 u3⟩, c3⟩
  have := card_le_card sub
  rw [card_eq_three.mpr ⟨_, _, _, n12, n13, n23, rfl⟩] at this
  omega

/-- Two middles: if the triangles `h ≠ h'` both share an edge with `w` and with `q`, all four of
one colour, and `w`, `q` meet only in `a`, then `(w ∪ q) \ {a}` is a fan four-cycle at `a` and
the pair `w \ {a}` lies in a colour class of at least four of its pairs. -/
lemma two_middles (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} {w q h h' : Finset α}
    (w3 : w ∈ X.powersetCard 3) (q3 : q ∈ X.powersetCard 3) (h3 : h ∈ X.powersetCard 3)
    (h3' : h' ∈ X.powersetCard 3)
    (hw : a ∈ h ∧ a ∈ w ∧ h ≠ w ∧ c h = c w ∧ (h ∩ w).card = 2)
    (hq : a ∈ h ∧ a ∈ q ∧ h ≠ q ∧ c h = c q ∧ (h ∩ q).card = 2)
    (hw' : a ∈ h' ∧ a ∈ w ∧ h' ≠ w ∧ c h' = c w ∧ (h' ∩ w).card = 2)
    (hq' : a ∈ h' ∧ a ∈ q ∧ h' ≠ q ∧ c h' = c q ∧ (h' ∩ q).card = 2)
    (wq : w ≠ q) (iwq : (w ∩ q).card ≠ 2) (hh : h ≠ h') :
    w ∩ q = {a} ∧ (w ∪ q).erase a ∈ (X.erase a).powersetCard 4 ∧ cycC c a ((w ∪ q).erase a) ∧
    w.erase a ∈ ((((w ∪ q).erase a).powersetCard 2).filter (fun e => 4 ≤
      ((((w ∪ q).erase a).powersetCard 2).filter
        (fun e' => c (insert a e') = c (insert a e))).card)) := by
  obtain ⟨wX, wc⟩ := mem_powersetCard.mp w3
  obtain ⟨qX, qc⟩ := mem_powersetCard.mp q3
  obtain ⟨-, hc⟩ := mem_powersetCard.mp h3
  obtain ⟨-, hc'⟩ := mem_powersetCard.mp h3'
  have aw := hw.2.1
  have aq := hq.2.1
  have ah := hw.1
  have ah' := hw'.1
  have wq1 : w ∩ q = {a} := by
    have le : (w ∩ q).card ≤ 3 := wc ▸ card_le_card inter_subset_left
    have ne3 : (w ∩ q).card ≠ 3 := by
      intro k
      exact wq ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    have pos : a ∈ w ∩ q := mem_inter.mpr ⟨aw, aq⟩
    have c1 : (w ∩ q).card = 1 := by have := card_pos.mpr ⟨a, pos⟩; omega
    obtain ⟨z, hz⟩ := card_eq_one.mp c1
    rw [hz] at pos ⊢
    rw [mem_singleton.mp pos]
  have only (z : α) (zw : z ∈ w) (zq : z ∈ q) : z = a := by
    have : z ∈ w ∩ q := mem_inter.mpr ⟨zw, zq⟩
    rw [wq1] at this
    exact mem_singleton.mp this
  have sub_union (t : Finset α) (tc : t.card = 3) (tw : (t ∩ w).card = 2)
      (tq : (t ∩ q).card = 2) : t ⊆ w ∪ q := by
    have i1 : (t ∩ w) ∩ (t ∩ q) ⊆ w ∩ q := fun z hz => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp hz).1).2, (mem_inter.mp (mem_inter.mp hz).2).2⟩
    have i2 := card_le_card i1
    rw [wq1, card_singleton] at i2
    have uu := card_union_add_card_inter (t ∩ w) (t ∩ q)
    have e : (t ∩ w) ∪ (t ∩ q) = t :=
      eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) (by omega)
    intro z hz
    rw [← e] at hz
    rcases mem_union.mp hz with hz | hz
    · exact mem_union_left _ (mem_inter.mp hz).2
    · exact mem_union_right _ (mem_inter.mp hz).2
  have hs := sub_union h hc hw.2.2.2.2 hq.2.2.2.2
  have hs' := sub_union h' hc' hw'.2.2.2.2 hq'.2.2.2.2
  have hh1 : ∀ u ∈ h, u ∈ h' → u = a := by
    intro u uh uh'
    by_contra ua
    rcases mem_union.mp (hs uh) with uw | uq
    · exact no_three X c edges ua w3 h3 h3' aw uw ah uh ah' uh' hw.2.2.2.1 hw'.2.2.2.1
        hw.2.2.1.symm hw'.2.2.1.symm hh
    · exact no_three X c edges ua q3 h3 h3' aq uq ah uh ah' uh' hq.2.2.2.1 hq'.2.2.2.1
        hq.2.2.1.symm hq'.2.2.1.symm hh
  -- the labels
  have one (s : Finset α) (hs2 : s.card = 2) (as : a ∈ s) : ∃ b, s.erase a = {b} :=
    card_eq_one.mp (by rw [card_erase_of_mem as, hs2])
  obtain ⟨b, hb⟩ := one (h ∩ w) hw.2.2.2.2 (mem_inter.mpr ⟨ah, aw⟩)
  obtain ⟨k, hk⟩ := one (h ∩ q) hq.2.2.2.2 (mem_inter.mpr ⟨ah, aq⟩)
  have bmem : b ∈ (h ∩ w).erase a := by rw [hb]; exact mem_singleton_self b
  have kmem : k ∈ (h ∩ q).erase a := by rw [hk]; exact mem_singleton_self k
  obtain ⟨ba, bhw⟩ := mem_erase.mp bmem
  obtain ⟨bh, bw⟩ := mem_inter.mp bhw
  obtain ⟨ka, khq⟩ := mem_erase.mp kmem
  obtain ⟨kh, kq⟩ := mem_inter.mp khq
  have two (s : Finset α) (hs3 : s.card = 3) (as : a ∈ s) (v : α) (vs : v ∈ s) (va : v ≠ a) :
      ∃ x, (s.erase a).erase v = {x} :=
    card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨va, vs⟩), card_erase_of_mem as, hs3])
  obtain ⟨x, hx⟩ := two w wc aw b bw ba
  obtain ⟨y, hy⟩ := two q qc aq k kq ka
  have xmem : x ∈ (w.erase a).erase b := by rw [hx]; exact mem_singleton_self x
  have ymem : y ∈ (q.erase a).erase k := by rw [hy]; exact mem_singleton_self y
  obtain ⟨xb, xwa⟩ := mem_erase.mp xmem
  obtain ⟨xa, xw⟩ := mem_erase.mp xwa
  obtain ⟨yk, yqa⟩ := mem_erase.mp ymem
  obtain ⟨ya, yq⟩ := mem_erase.mp yqa
  have bk : b ≠ k := fun e => ba (only b bw (e ▸ kq))
  have xk : x ≠ k := fun e => xa (only x xw (e ▸ kq))
  have xy : x ≠ y := fun e => xa (only x xw (e ▸ yq))
  have by' : b ≠ y := fun e => ba (only b bw (e ▸ yq))
  have tri3 (s : Finset α) (sc : s.card = 3) (p₁ p₂ p₃ : α) (m1 : p₁ ∈ s) (m2 : p₂ ∈ s)
      (m3 : p₃ ∈ s) (n12 : p₁ ≠ p₂) (n13 : p₁ ≠ p₃) (n23 : p₂ ≠ p₃) : s = {p₁, p₂, p₃} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [sc, card_eq_three.mpr ⟨p₁, p₂, p₃, n12, n13, n23, rfl⟩]
  have wE : w = {a, x, b} := tri3 w wc a x b aw xw bw (Ne.symm xa) (Ne.symm ba) xb
  have hE : h = {a, b, k} := tri3 h hc a b k ah bh kh (Ne.symm ba) (Ne.symm ka) bk
  have qE : q = {a, k, y} := tri3 q qc a k y aq kq yq (Ne.symm ka) (Ne.symm ya) (Ne.symm yk)
  have avoid (z : α) (hz : z ∈ h') : z = a ∨ z = x ∨ z = y := by
    have zb : z ≠ b := fun e => ba (hh1 b bh (e ▸ hz))
    have zk : z ≠ k := fun e => ka (hh1 k kh (e ▸ hz))
    rcases mem_union.mp (hs' hz) with zw | zq
    · rw [wE] at zw
      simp only [mem_insert, mem_singleton] at zw
      rcases zw with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact absurd e zb
    · rw [qE] at zq
      simp only [mem_insert, mem_singleton] at zq
      rcases zq with e | e | e
      · exact Or.inl e
      · exact absurd e zk
      · exact Or.inr (Or.inr e)
  have hE' : h' = {a, y, x} := by
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton]
      rcases avoid z hz with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
      · exact Or.inr (Or.inl e)
    · rw [hc']; exact card_le_three
  have QE : (w ∪ q).erase a = {x, b, k, y} := by
    rw [wE, qE]
    ext z
    simp only [mem_erase, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨za, (e | e | e) | (e | e | e)⟩
      · exact absurd e za
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact absurd e za
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    · rintro (e | e | e | e)
      · exact ⟨e ▸ xa, Or.inl (Or.inr (Or.inl e))⟩
      · exact ⟨e ▸ ba, Or.inl (Or.inr (Or.inr e))⟩
      · exact ⟨e ▸ ka, Or.inr (Or.inr (Or.inl e))⟩
      · exact ⟨e ▸ ya, Or.inr (Or.inr (Or.inr e))⟩
  have Q4 : ((w ∪ q).erase a).card = 4 := by
    rw [QE, card_insert_of_notMem (by simp [xb, xk, xy]),
      card_insert_of_notMem (by simp [bk, by']), card_pair yk.symm]
  have cwq : c q = c w := hq.2.2.2.1.symm.trans hw.2.2.2.1
  refine ⟨wq1, mem_powersetCard.mpr ⟨erase_subset_erase a (union_subset wX qX), Q4⟩, ?_, ?_⟩
  · refine ⟨c w, x, b, k, y, QE, ?_, ?_, ?_, ?_⟩
    · rw [← wE]
    · rw [← hE]; exact hw.2.2.2.1
    · rw [← qE]; exact cwq
    · rw [← hE']; exact hw'.2.2.2.1
  · have ew : (w.erase a).card = 2 := by rw [card_erase_of_mem aw, wc]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase a subset_union_left, ew⟩, ?_⟩
    have n_wh : w ≠ h := hw.2.2.1.symm
    have n_wh' : w ≠ h' := hw'.2.2.1.symm
    have n_hq : h ≠ q := hq.2.2.1
    have n_qh' : q ≠ h' := hq'.2.2.1.symm
    have c4 : ({w, h, q, h'} : Finset (Finset α)).card = 4 := by
      rw [card_insert_of_notMem (by simp [n_wh, wq, n_wh']),
        card_insert_of_notMem (by simp [n_hq, hh]), card_pair n_qh']
    have facts : ∀ t ∈ ({w, h, q, h'} : Finset (Finset α)), a ∈ t ∧ t ⊆ w ∪ q ∧ t.card = 3 ∧
        c t = c w := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨aw, subset_union_left, wc, rfl⟩
      · exact ⟨ah, hs, hc, hw.2.2.2.1⟩
      · exact ⟨aq, subset_union_right, qc, cwq⟩
      · exact ⟨ah', hs', hc', hw'.2.2.2.1⟩
    rw [← c4]
    apply card_le_card_of_injOn (fun t => t.erase a)
    · intro t ht
      obtain ⟨at_, ts, tc, ct⟩ := facts t ht
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase a ts, ?_⟩, ?_⟩
      · rw [card_erase_of_mem at_, tc]
      · change c (insert a (t.erase a)) = c (insert a (w.erase a))
        rw [insert_erase at_, insert_erase aw, ct]
    · intro t ht t' ht' e
      have e' : t.erase a = t'.erase a := e
      rw [← insert_erase (facts t ht).1, e', insert_erase (facts t' ht').1]

/-- The refined vertex budget: the distance-two pairs of link edges are counted exactly, and
the only loss comes from four-cycle components, which are fan four-cycles. -/
lemma vertex_bound4 (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (hE : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧ c (p Y) = c (q Y) ∧
       p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
       (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    2 * Ea.card + 3 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 1260 +
      2 * ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card +
      4 * (((X.erase a).powersetCard 4).filter (fun Q => OMA.FanCount.cycC c a Q)).card := by
  set G := ((X.powersetCard 3).filter (a ∈ ·)) with hG
  have G3 : ∀ g ∈ G, g ∈ X.powersetCard 3 ∧ a ∈ g := fun g hg => mem_filter.mp hg
  have Gcard : G.card = 630 := by
    have e : G = (X.powersetCard 3).filter ({a} ⊆ ·) := by
      rw [hG]; exact filter_congr (fun T _ => singleton_subset_iff.symm)
    rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), hX,
      card_singleton]; decide
  have Ale : ∀ g ∈ G, (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ 2 := by
    intro g hg
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (partner_le X c edges (G3 g hg).1 (G3 g hg).2)
  let N (g : Finset α) := (G.filter (fun q => c q = c g)).erase g
  let W (g : Finset α) := (N g).filter (fun q => (g ∩ q).card ≠ 2 ∧
    ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
  let Eg (g : Finset α) := Ea.filter (fun Y => p Y = g ∨ q Y = g)
  have aE : ∀ Y ∈ Ea, a ∈ p Y ∧ a ∈ q Y := by
    intro Y hY
    have : a ∈ p Y ∩ q Y := by rw [(hE Y hY).2.2.2.1]; exact mem_singleton_self a
    exact mem_inter.mp this
  -- step 1: three disjoint kinds of partners
  have step1 : ∀ g ∈ G, (Eg g).card + (W g).card + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ (N g).card := by
    intro g hg
    obtain ⟨g3, ag⟩ := G3 g hg
    have splitN := card_filter_add_card_filter_not (s := N g) (fun q => (g ∩ q).card = 2)
    have splitM := card_filter_add_card_filter_not
      (s := (N g).filter (fun q => ¬ (g ∩ q).card = 2))
      (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
    have hA : (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ ((N g).filter (fun q => (g ∩ q).card = 2)).card := by
      apply card_le_card
      intro q hq
      obtain ⟨hqG, adj⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨adj.2.2.1.symm, mem_filter.mpr ⟨hqG, adj.2.2.2.1.symm⟩⟩,
        adj.2.2.2.2⟩
    have hW : W g = ((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2)) := by
      simp only [W, filter_filter]
    let other (Y : Finset α) := if p Y = g then q Y else p Y
    have key : ∀ Y ∈ Eg g, other Y ∈ X.powersetCard 3 ∧ c (other Y) = c g ∧
        g ∩ other Y = {a} ∧ g ∪ other Y = Y := by
      intro Y hY
      obtain ⟨hYE, hg'⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, int, un⟩ := hE Y hYE
      by_cases e : p Y = g
      · simp only [other, if_pos e]
        refine ⟨q3, ?_, ?_, ?_⟩ <;> rw [← e]
        · exact col.symm
        · exact int
        · exact un
      · have e2 : q Y = g := hg'.resolve_left e
        simp only [other, if_neg e]
        refine ⟨p3, ?_, ?_, ?_⟩ <;> rw [← e2]
        · exact col
        · rw [inter_comm]; exact int
        · rw [union_comm]; exact un
    have hEle : (Eg g).card ≤ (((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ¬ ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))).card := by
      apply card_le_card_of_injOn other
      · intro Y hY
        obtain ⟨o3, oc, oi, ou⟩ := key Y hY
        have hYE := (mem_filter.mp hY).1
        have ao : a ∈ other Y := by
          have : a ∈ g ∩ other Y := by rw [oi]; exact mem_singleton_self a
          exact (mem_inter.mp this).2
        have ne : other Y ≠ g := by
          intro h
          rw [h, inter_self] at oi
          have := (mem_powersetCard.mp g3).2
          rw [oi, card_singleton] at this
          omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem_filter.mpr
          ⟨mem_filter.mpr ⟨o3, ao⟩, oc⟩⟩, by rw [oi, card_singleton]; omega⟩, ?_⟩
        exact no_middle g3 oi ou (clean Y hYE)
      · intro Y hY Z hZ e
        rw [← (key Y hY).2.2.2, ← (key Z hZ).2.2.2]
        exact congrArg (g ∪ ·) e
    rw [hW]
    omega
  -- step 2: each E-set is counted at both of its triangles
  have step2 : 2 * Ea.card ≤ ∑ g ∈ G, (Eg g).card := by
    rw [exchange G Ea (fun g Y => p Y = g ∨ q Y = g)]
    calc 2 * Ea.card = ∑ Y ∈ Ea, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum (fun Y hY => by
          obtain ⟨p3, q3, -, int, -⟩ := hE Y hY
          have ne : p Y ≠ q Y := by
            intro h
            rw [h, inter_self] at int
            have := (mem_powersetCard.mp q3).2
            rw [int, card_singleton] at this
            omega
          have sub : ({p Y, q Y} : Finset (Finset α)) ⊆ G.filter (fun g => p Y = g ∨ q Y = g) := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_filter.mpr ⟨mem_filter.mpr ⟨p3, (aE Y hY).1⟩, Or.inl rfl⟩
            · rw [mem_singleton.mp hz]
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨q3, (aE Y hY).2⟩, Or.inr rfl⟩
          have := card_le_card sub
          rw [card_pair ne] at this
          exact this)
  -- step 4': exact count of distance-two pairs, losing only at four-cycle components
  have pair2 : ∀ (s : Finset (Finset α)), s.card ≤ 2 → ∀ u ∈ s, ∀ v ∈ s, ∀ u' ∈ s, ∀ v' ∈ s,
      u ≠ v → u' ≠ v' → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
    intro s hs u hu v hv u' hu' v' hv' huv huv'
    have mem2 : ∀ z ∈ s, z = u' ∨ z = v' := by
      intro z hz
      by_contra hne
      push Not at hne
      have sub : ({z, u', v'} : Finset (Finset α)) ⊆ s := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have := card_le_card sub
      rw [card_eq_three.mpr ⟨z, u', v', hne.1, hne.2, huv', rfl⟩] at this
      omega
    rcases mem2 u hu with e1 | e1 <;> rcases mem2 v hv with e2 | e2
    · exact absurd (e1.trans e2.symm) huv
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
    · exact absurd (e1.trans e2.symm) huv
  have goodpair : ∀ h ∈ G, ∀ w ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)),
      ∀ v ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w ≠ v →
      (∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) →
      (w ∩ v).card ≠ 2 := by
    intro h hh w hw v hv wv ⟨w₁, h1, w₂, h2, n12, i12⟩
    rcases pair2 _ (Ale h hh) w hw v hv w₁ h1 w₂ h2 wv n12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact i12
    · rw [e1, e2, inter_comm]; exact i12
  have T1 : 2 * (G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card ≤
      ∑ h ∈ G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2),
        (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag.card := by
    calc _ = ∑ h ∈ G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2), 2 := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by
          apply sum_le_sum
          intro h hh
          obtain ⟨-, w₁, h1, w₂, h2, ne, -⟩ := mem_filter.mp hh
          have sub : ({(w₁, w₂), (w₂, w₁)} : Finset (Finset α × Finset α)) ⊆
              (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag := by
            intro y hy
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact mem_offDiag.mpr ⟨h1, h2, ne⟩
            · exact mem_offDiag.mpr ⟨h2, h1, ne.symm⟩
          have := card_le_card sub
          rw [card_pair (fun e => ne (Prod.mk.inj e).1)] at this
          exact this
  have T2 : ∑ h ∈ G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2),
        (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag.card =
      ∑ y ∈ G ×ˢ G, ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card := by
    refine (sum_congr rfl (fun h _ => ?_)).trans (exchange _ (G ×ˢ G) (fun h y => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag))
    congr 1
    ext y
    simp only [mem_filter]
    constructor
    · intro hy
      exact ⟨mem_product.mpr ⟨(mem_filter.mp (mem_offDiag.mp hy).1).1,
        (mem_filter.mp (mem_offDiag.mp hy).2.1).1⟩, hy⟩
    · exact fun k => k.2
  have fib_le : ∀ y ∈ G ×ˢ G, ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card ≤
      (if y.2 ∈ W y.1 then 1 else 0) + (if 2 ≤ ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card then 1 else 0) := by
    intro y hy
    obtain ⟨y1G, -⟩ := mem_product.mp hy
    have le2 : ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card ≤ 2 := by
      refine (card_le_card ?_).trans (Ale y.1 y1G)
      intro h hh
      obtain ⟨hgood, hy'⟩ := mem_filter.mp hh
      obtain ⟨hG', -⟩ := mem_filter.mp hgood
      exact mem_filter.mpr ⟨hG', adjR_symm (mem_filter.mp (mem_offDiag.mp hy').1).2⟩
    by_cases pos : ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card = 0
    · rw [pos]; exact Nat.zero_le _
    · obtain ⟨h, hh⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
      obtain ⟨hgood, hy'⟩ := mem_filter.mp hh
      obtain ⟨hG', gd⟩ := mem_filter.mp hgood
      obtain ⟨m1, m2, ne⟩ := mem_offDiag.mp hy'
      have a1 := (mem_filter.mp m1).2
      have a2 := (mem_filter.mp m2).2
      have inW : y.2 ∈ W y.1 := by
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm ne, mem_filter.mpr ⟨(mem_filter.mp m2).1,
          a2.2.2.2.1.symm.trans a1.2.2.2.1⟩⟩, goodpair h hG' y.1 m1 y.2 m2 ne gd, h,
          (G3 h hG').1, adjR_symm a1, adjR_symm a2⟩
      rw [if_pos inW]
      split_ifs <;> omega
  have T3 := sum_le_sum fib_le
  rw [sum_add_distrib, ← card_filter, ← card_filter,
    card_filter_prod G G (fun g q => q ∈ W g)] at T3
  have Wsub : ∀ g ∈ G, G.filter (fun q => q ∈ W g) = W g := by
    intro g _
    ext q
    simp only [mem_filter]
    exact ⟨fun k => k.2, fun k => ⟨(mem_filter.mp (mem_erase.mp (mem_filter.mp k).1).2).1, k⟩⟩
  rw [show (∑ g ∈ G, (G.filter (fun q => q ∈ W g)).card) = ∑ g ∈ G, (W g).card from
    sum_congr rfl (fun g hg => by rw [Wsub g hg])] at T3
  have key : ∀ y ∈ (G ×ˢ G).filter (fun y => 2 ≤ ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card),
      a ∈ y.1 ∧ a ∈ y.2 ∧ y.1 ∩ y.2 = {a} ∧ (y.1 ∪ y.2).erase a ∈ (X.erase a).powersetCard 4 ∧
      OMA.FanCount.cycC c a ((y.1 ∪ y.2).erase a) ∧
      y.1.erase a ∈ ((((y.1 ∪ y.2).erase a).powersetCard 2).filter (fun e => 4 ≤
        ((((y.1 ∪ y.2).erase a).powersetCard 2).filter
          (fun e' => c (insert a e') = c (insert a e))).card)) := by
    intro y hy
    obtain ⟨hy, two⟩ := mem_filter.mp hy
    obtain ⟨y1G, y2G⟩ := mem_product.mp hy
    obtain ⟨h, hh, h', hh', hne⟩ := one_lt_card.mp (show 1 < ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card by omega)
    obtain ⟨hgood, hy1⟩ := mem_filter.mp hh
    obtain ⟨hG1, gd⟩ := mem_filter.mp hgood
    obtain ⟨hgood', hy2⟩ := mem_filter.mp hh'
    obtain ⟨hG2, -⟩ := mem_filter.mp hgood'
    obtain ⟨m1, m2, ne⟩ := mem_offDiag.mp hy1
    obtain ⟨m1', m2', -⟩ := mem_offDiag.mp hy2
    have r := OMA.FanCount.two_middles X c edges (G3 y.1 y1G).1 (G3 y.2 y2G).1 (G3 h hG1).1
      (G3 h' hG2).1 (mem_filter.mp m1).2 (mem_filter.mp m2).2 (mem_filter.mp m1').2
      (mem_filter.mp m2').2 ne (goodpair h hG1 y.1 m1 y.2 m2 ne gd) hne
    exact ⟨(G3 y.1 y1G).2, (G3 y.2 y2G).2, r⟩
  have T4 : ((G ×ˢ G).filter (fun y => 2 ≤ ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card)).card ≤
      4 * (((X.erase a).powersetCard 4).filter (fun Q => OMA.FanCount.cycC c a Q)).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun y => (y.1 ∪ y.2).erase a)
    · intro y hy
      obtain ⟨-, -, -, hQ, cyc, -⟩ := key y hy
      exact mem_filter.mpr ⟨hQ, cyc⟩
    · intro Q hQ
      refine le_trans ?_ (OMA.FanCount.big_le_four X c edges ha (mem_filter.mp hQ).1)
      apply card_le_card_of_injOn (fun y => y.1.erase a)
      · intro y hy
        obtain ⟨hy, e⟩ := mem_filter.mp hy
        obtain ⟨-, -, -, -, -, big⟩ := key y hy
        have e' : (y.1 ∪ y.2).erase a = Q := e
        rw [e'] at big
        exact big
      · intro y hy y' hy' e
        obtain ⟨hy, ey⟩ := mem_filter.mp hy
        obtain ⟨hy', ey'⟩ := mem_filter.mp hy'
        obtain ⟨a1, a2, i12, -⟩ := key y hy
        obtain ⟨a1', a2', i12', -⟩ := key y' hy'
        have e1 : y.1 = y'.1 := by
          have e0 : y.1.erase a = y'.1.erase a := e
          rw [← insert_erase a1, e0, insert_erase a1']
        have ey0 : (y.1 ∪ y.2).erase a = Q := ey
        have ey0' : (y'.1 ∪ y'.2).erase a = Q := ey'
        have e2 : y.2 = y'.2 := by
          rw [OMA.FanCount.recover i12 a2, OMA.FanCount.recover i12' a2', ey0, ey0', e1]
        exact Prod.ext e1 e2
  -- step 5: per-edge inequality
  have step5' : ∀ g ∈ G, (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ 1 + (if (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) +
      (if 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) := by
    intro g hg
    have := Ale g hg
    by_cases hg2 : (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
    · rw [if_pos hg2, if_neg (fun h => h.2 hg2)]; omega
    · rw [if_neg hg2]
      by_cases h2 : 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card
      · rw [if_pos ⟨h2, hg2⟩]; omega
      · rw [if_neg (fun h => h2 h.1)]; omega
  have s5 := sum_le_sum step5'
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, Gcard] at s5
  have htri : (∑ g ∈ G, if 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) =
      (G.filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := (card_filter _ _).symm
  have s1 := sum_le_sum step1
  simp only [sum_add_distrib] at s1
  have hN : ∀ g ∈ G, (N g).card = (G.filter (fun q => c q = c g)).card - 1 := by
    intro g hg
    exact card_erase_of_mem (mem_filter.mpr ⟨hg, rfl⟩ : g ∈ G.filter (fun q => c q = c g))
  rw [sum_congr rfl hN] at s1
  simp only [← hG] at *
  have hgood : (∑ g ∈ G, if (∃ w₁ ∈ G.filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) =
      (G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card := (card_filter _ _).symm
  omega
-- END EXACT FANCOUNT SOURCE BLOCK

end OMA.FanCount

-- BEGIN EXACT DEFICIT SOURCE BLOCK
namespace OMA.DenseManyDef
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma adj_upper_def (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) ≤ 22644 := by
  have sub : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)) ⊆ (X.powersetCard 2).biUnion (fun B =>
      ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) := by
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    refine mem_biUnion.mpr ⟨x.1 ∩ x.2, mem_powersetCard.mpr
      ⟨inter_subset_left.trans (mem_powersetCard.mp h1).1, int⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h1, inter_subset_left⟩,
      mem_filter.mpr ⟨h2, inter_subset_right⟩⟩, ne, col⟩
  have le := (card_le_card sub).trans card_biUnion_le
  have each : ∀ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card + (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) = 34 := by
    intro B hB
    obtain ⟨bx, sb⟩ := mem_powersetCard.mp hB
    have := pair_ordered_le X B c hX bx sb (edges B bx sb)
    omega
  have tot : ∑ B ∈ X.powersetCard 2, (((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card + (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) = 22644 := by
    rw [sum_congr rfl each, sum_const, card_powersetCard, hX, smul_eq_mul,
      show Nat.choose 37 2 = 666 by decide]
  rw [sum_add_distrib] at tot
  omega
-- END EXACT DEFICIT SOURCE BLOCK

end OMA.DenseManyDef

namespace W08CountSupportGuards

open Finset
open scoped Classical

/-- Capture both decisions before unfolding an opaque predicate. -/
private theorem filter_transport {β : Type*} (s t : Finset β)
    (p q : β → Prop) (dp : DecidablePred p) (dq : DecidablePred q)
    (sets : s = t) (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter β p dp s = @Finset.filter β q dq t := by
  subst t
  exact @_root_.Finset.filter_congr β p q dp dq s h

/-- Independent expanded target for the existing local four-cycle budget.
Every hypothesis and every counted predicate is explicit. -/
theorem vertex_bound4_explicit {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α))
    (p q : Finset α → Finset α)
    (chosen : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧
      c (p Y) = c (q Y) ∧ p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3,
      g ≠ h → c g = c h → (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    2 * Ea.card +
      3 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧
            (g ∩ w).card = 2)).card ≤
      (∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun q => c q = c g)).card - 1)) + 1260 +
      2 * (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun g =>
          2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧
              (g ∩ w).card = 2)).card ∧
          ¬ (∃ w₁ ∈ (((X.powersetCard 3).filter (a ∈ ·)).filter
              (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧
                (g ∩ w).card = 2)),
            ∃ w₂ ∈ (((X.powersetCard 3).filter (a ∈ ·)).filter
              (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧
                (g ∩ w).card = 2)),
              w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card +
      4 * (((X.erase a).powersetCard 4).filter
        (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
          Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧
            c {a, b₂, b₃} = r ∧ c {a, b₃, b₄} = r ∧
            c {a, b₄, b₁} = r)).card := by
  have candidate := _root_.OMA.FanCount.vertex_bound4 X c hX edges ha Ea p q chosen clean
  have fan_eq :
      (((X.erase a).powersetCard 4).filter
        (fun Q => _root_.OMA.FanCount.cycC c a Q)).card =
      (((X.erase a).powersetCard 4).filter
        (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
          Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧
            c {a, b₂, b₃} = r ∧ c {a, b₃, b₄} = r ∧
            c {a, b₄, b₁} = r)).card := by
    apply congrArg Finset.card
    apply filter_transport
    · rfl
    · intro Q hQ
      rfl
  rw [fan_eq] at candidate
  exact candidate

/-- Independent expanded target for the existing ordered chord-deficit cap.
The deficit uses 34 minus an ordered-pair count, with natural subtraction. -/
theorem adj_upper_def_explicit {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧
        (x.1 ∩ x.2).card = 2)).card +
      (∑ B ∈ X.powersetCard 2,
        (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter
            (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) ≤ 22644 :=
  _root_.OMA.DenseManyDef.adj_upper_def X c hX edges

end W08CountSupportGuards

#print axioms _root_.OMA.FanCount.vertex_bound4
#print axioms _root_.OMA.DenseManyDef.adj_upper_def
#print axioms _root_.W08CountSupportGuards.vertex_bound4_explicit
#print axioms _root_.W08CountSupportGuards.adj_upper_def_explicit

