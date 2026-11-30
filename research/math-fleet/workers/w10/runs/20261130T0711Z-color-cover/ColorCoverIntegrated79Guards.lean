namespace MathFleetColorCoverAudit

universe u_guard v_guard w_guard

theorem coloring_exists_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (α : Type w_guard) :
    _root_.Nonempty ((_root_.MathFleetColorCover.extension G I).Coloring α) ↔
      ∃ c : G.Coloring α, ∃ a : α, ∀ j : J, ∃ b : α,
        b ≠ a ∧ ∀ v : V, v ∈ I j → c v ≠ b :=
  _root_.MathFleetColorCover.coloring_exists_iff G I α

theorem not_coloring_exists_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (α : Type w_guard) :
    ¬ _root_.Nonempty ((_root_.MathFleetColorCover.extension G I).Coloring α) ↔
      ∀ c : G.Coloring α, ∀ a : α, ∃ j : J, ∀ b : α,
        b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.not_coloring_exists_iff G I α

theorem colorable_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (k : _root_.Nat) :
    (_root_.MathFleetColorCover.extension G I).Colorable k ↔
      ∃ c : G.Coloring (_root_.Fin k), ∃ a : _root_.Fin k,
        ∀ j : J, ∃ b : _root_.Fin k,
          b ≠ a ∧ ∀ v : V, v ∈ I j → c v ≠ b :=
  _root_.MathFleetColorCover.colorable_iff G I k

theorem not_colorable_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (k : _root_.Nat) :
    ¬ (_root_.MathFleetColorCover.extension G I).Colorable k ↔
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j : J, ∀ b : _root_.Fin k,
          b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.not_colorable_iff G I k

theorem colorable_succ
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    {k : _root_.Nat} (hk : 0 < k) (hc : G.Colorable k) :
    (_root_.MathFleetColorCover.extension G I).Colorable (k + 1) :=
  _root_.MathFleetColorCover.colorable_succ G I hk hc

theorem chromaticNumber_eq_succ_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    {k : _root_.Nat} (hk : 0 < k) (hc : G.Colorable k) :
    (_root_.MathFleetColorCover.extension G I).chromaticNumber = (k : ℕ∞) + 1 ↔
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j : J, ∀ b : _root_.Fin k,
          b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.chromaticNumber_eq_succ_iff G I hk hc

theorem cliqueFree_three
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    (hG : G.CliqueFree 3) (hI : ∀ j : J, G.IsIndepSet (I j)) :
    (_root_.MathFleetColorCover.extension G I).CliqueFree 3 :=
  _root_.MathFleetColorCover.cliqueFree_three G I hG hI

theorem cliqueFree_three_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) :
    (_root_.MathFleetColorCover.extension G I).CliqueFree 3 ↔
      G.CliqueFree 3 ∧ ∀ j : J, G.IsIndepSet (I j) :=
  _root_.MathFleetColorCover.cliqueFree_three_iff G I

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_reverse_guard

theorem decomposition_iso
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) :
    _root_.Nonempty (
      _root_.SimpleGraph.Iso
        (_root_.MathFleetColorCover.extension
          (_root_.MathFleetColorCover.baseAt G a)
          (_root_.MathFleetColorCover.neighborhoodsAt G a)) G) :=
  _root_.MathFleetColorCover.decomposition_iso G a hN

theorem colorable_at_iff
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : _root_.Nat) :
    G.Colorable k ↔
      ∃ c : (_root_.MathFleetColorCover.baseAt G a).Coloring (_root_.Fin k),
        ∃ b : _root_.Fin k,
          ∀ j : _root_.MathFleetColorCover.CloneAt G a, ∃ d : _root_.Fin k,
            d ≠ b ∧ ∀ x : _root_.MathFleetColorCover.OriginalAt G a,
              x ∈ _root_.MathFleetColorCover.neighborhoodsAt G a j → c x ≠ d :=
  _root_.MathFleetColorCover.colorable_at_iff G a hN k

theorem not_colorable_at_iff
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : _root_.Nat) :
    ¬ G.Colorable k ↔
      ∀ c : (_root_.MathFleetColorCover.baseAt G a).Coloring (_root_.Fin k),
        ∀ b : _root_.Fin k,
          ∃ j : _root_.MathFleetColorCover.CloneAt G a,
            ∀ d : _root_.Fin k, d ≠ b →
              ∃ x : _root_.MathFleetColorCover.OriginalAt G a,
                x ∈ _root_.MathFleetColorCover.neighborhoodsAt G a j ∧ c x = d :=
  _root_.MathFleetColorCover.not_colorable_at_iff G a hN k

theorem card_decomposition
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    [_root_.Fintype (_root_.MathFleetColorCover.OriginalAt G a)]
    [_root_.Fintype (_root_.MathFleetColorCover.CloneAt G a)] :
    _root_.Fintype.card V =
      _root_.Fintype.card (_root_.MathFleetColorCover.OriginalAt G a) +
      _root_.Fintype.card (_root_.MathFleetColorCover.CloneAt G a) + 1 :=
  _root_.MathFleetColorCover.card_decomposition G a

theorem base_chromaticNumber_eq_of_vertex_critical
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a))
    {k : _root_.Nat} (hk : 0 < k)
    (hG : ¬ G.Colorable (k + 1))
    (hdelete : (G.induce {x : V | x ≠ a}).Colorable (k + 1)) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_vertex_critical
    G a hN hk hG hdelete

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_minimal_guard

theorem deletion_colorable_of_order_minimality
    {V : Type u_minimal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    (k : _root_.Nat)
    (htriangle : G.CliqueFree 3)
    (hsmall :
      ∀ n : _root_.Nat, n < _root_.Fintype.card V →
        ∀ H : _root_.SimpleGraph (_root_.Fin n),
          H.CliqueFree 3 → H.Colorable k) :
    (G.induce {x : V | x ≠ a}).Colorable k :=
  _root_.MathFleetColorCover.deletion_colorable_of_order_minimality
    G a k htriangle hsmall

theorem base_chromaticNumber_eq_of_order_minimality
    {V : Type u_minimal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hsmall :
      ∀ n : _root_.Nat, n < _root_.Fintype.card V →
        ∀ H : _root_.SimpleGraph (_root_.Fin n),
          H.CliqueFree 3 → H.Colorable (k + 1)) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_order_minimality
    G a hk htriangle hnot hsmall

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_exact_guard

theorem exists_exact_successor_subgraph
    {n : _root_.Nat}
    (G : _root_.SimpleGraph (_root_.Fin n))
    (k : _root_.Nat) (hk : 1 ≤ k)
    (hnot : ¬ G.Colorable k) :
    ∃ H : _root_.SimpleGraph (_root_.Fin n),
      H ≤ G ∧ H.chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.exists_exact_successor_subgraph G k hk hnot

theorem smaller_colorable_of_exact_order_bound
    (k M : _root_.Nat) (hk : 1 ≤ k)
    (hbound :
      ∀ n : _root_.Nat, ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = (k : ℕ∞) + 1 → M ≤ n) :
    ∀ n : _root_.Nat, n < M →
      ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 → H.Colorable k :=
  _root_.MathFleetColorCover.smaller_colorable_of_exact_order_bound
    k M hk hbound

theorem base_chromaticNumber_eq_of_exact_order_minimality
    {V : Type u_exact_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hbound :
      ∀ n : _root_.Nat, ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1 →
            _root_.Fintype.card V ≤ n) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_exact_order_minimality
    G a hk htriangle hnot hbound

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_literal_guard

theorem base_chromaticNumber_eq_of_literal_minimum
    {V : Type u_literal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (horder :
      _root_.Fintype.card V =
        _root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1}) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_literal_minimum
    G a hk htriangle hnot horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_neighborhood_guard

theorem full_neighborhood_cover
    {V : Type u_neighborhood_guard}
    (G : _root_.SimpleGraph V)
    {k : _root_.Nat}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
      ∃ v : V, ∀ b : _root_.Fin k, b ≠ a →
        ∃ x : V, x ∈ G.neighborSet v ∧ c x = b :=
  _root_.MathFleetColorCover.full_neighborhood_cover G hchromatic

theorem full_neighborhood_extension
    {V : Type u_neighborhood_guard}
    (G : _root_.SimpleGraph V)
    {k : _root_.Nat}
    (hk : 0 < k)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    (_root_.MathFleetColorCover.extension G
      (fun v : V => G.neighborSet v)).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.full_neighborhood_extension G hk hchromatic

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_finite_cover_guard

theorem independent_cover_card
    {V : Type u_finite_cover_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    {k : _root_.Nat}
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∃ I : _root_.Fin (_root_.Fintype.card V) → _root_.Set V,
      (∀ j, G.IsIndepSet (I j)) ∧
      (∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b) :=
  _root_.MathFleetColorCover.independent_cover_card G htriangle hchromatic

theorem tau_le_of_independent_cover
    {V : Type u_finite_cover_guard}
    (G : _root_.SimpleGraph V)
    {k m : _root_.Nat}
    (hcover :
      ∃ I : _root_.Fin m → _root_.Set V,
        (∀ j, G.IsIndepSet (I j)) ∧
        (∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :
    _root_.MathFleetColorCover.tau G k ≤ m :=
  _root_.MathFleetColorCover.tau_le_of_independent_cover G hcover

theorem independent_cover_at_tau
    {V : Type u_finite_cover_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    {k : _root_.Nat}
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∃ I : _root_.Fin (_root_.MathFleetColorCover.tau G k) → _root_.Set V,
      (∀ j, G.IsIndepSet (I j)) ∧
      (∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b) :=
  _root_.MathFleetColorCover.independent_cover_at_tau G htriangle hchromatic

theorem tau_le_card
    {V : Type u_finite_cover_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    {k : _root_.Nat}
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    _root_.MathFleetColorCover.tau G k ≤ _root_.Fintype.card V :=
  _root_.MathFleetColorCover.tau_le_card G htriangle hchromatic

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_transport_guard v_transport_guard w_transport_guard

theorem independent_cover_of_finite_family
    {V : Type u_transport_guard}
    {J : Type v_transport_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    [_root_.Fintype J]
    {k : _root_.Nat}
    (hindependent : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j : J, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b) :
    ∃ I' : _root_.Fin (_root_.Fintype.card J) → _root_.Set V,
      (∀ j, G.IsIndepSet (I' j)) ∧
      (∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : V, x ∈ I' j ∧ c x = b) :=
  _root_.MathFleetColorCover.independent_cover_of_finite_family
    G I hindependent hcover

theorem independent_cover_map_iso
    {V : Type u_transport_guard}
    {W : Type w_transport_guard}
    (G : _root_.SimpleGraph V)
    (H : _root_.SimpleGraph W)
    (e : G ≃g H)
    {k m : _root_.Nat}
    (hcover :
      ∃ I : _root_.Fin m → _root_.Set V,
        (∀ j, G.IsIndepSet (I j)) ∧
        (∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :
    ∃ I : _root_.Fin m → _root_.Set W,
      (∀ j, H.IsIndepSet (I j)) ∧
      (∀ c : H.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : W, x ∈ I j ∧ c x = b) :=
  _root_.MathFleetColorCover.independent_cover_map_iso G H e hcover

theorem triangle_free_exact_witness
    (k : _root_.Nat) :
    ∃ n : _root_.Nat, ∃ G : _root_.SimpleGraph (_root_.Fin n),
      G.CliqueFree 3 ∧
        G.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) :=
  _root_.MathFleetColorCover.triangle_free_exact_witness k

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

theorem literal_minimum_cover_recurrence
    {k : _root_.Nat}
    (hk : 0 < k) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧
          H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1}) =
      1 + _root_.InfSet.sInf {m : _root_.Nat |
        ∃ n : _root_.Nat, ∃ F : _root_.SimpleGraph (_root_.Fin n),
          F.CliqueFree 3 ∧
            F.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) ∧
              m = n + _root_.InfSet.sInf {r : _root_.Nat |
                ∃ I : _root_.Fin r → _root_.Set (_root_.Fin n),
                  (∀ j, F.IsIndepSet (I j)) ∧
                  (∀ c : F.Coloring (_root_.Fin (k + 1)),
                    ∀ a : _root_.Fin (k + 1),
                    ∃ j, ∀ b : _root_.Fin (k + 1), b ≠ a →
                      ∃ x : _root_.Fin n, x ∈ I j ∧ c x = b)}} :=
  _root_.MathFleetColorCover.literal_minimum_cover_recurrence hk

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_minimum_decomposition_guard

theorem tau_base_eq_clone_card_of_literal_minimum
    {V : Type u_minimum_decomposition_guard}
    (G : _root_.SimpleGraph V)
    (a : V)
    [_root_.Fintype V]
    [_root_.Fintype (_root_.MathFleetColorCover.OriginalAt G a)]
    [_root_.Fintype (_root_.MathFleetColorCover.CloneAt G a)]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (horder :
      _root_.Fintype.card V =
        _root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1}) :
    (_root_.InfSet.sInf {r : _root_.Nat |
      ∃ I : _root_.Fin r →
          _root_.Set (_root_.MathFleetColorCover.OriginalAt G a),
        (∀ j, (_root_.MathFleetColorCover.baseAt G a).IsIndepSet (I j)) ∧
        (∀ c : (_root_.MathFleetColorCover.baseAt G a).Coloring
            (_root_.Fin (k + 1)),
          ∀ color : _root_.Fin (k + 1),
          ∃ j, ∀ b : _root_.Fin (k + 1), b ≠ color →
            ∃ x : _root_.MathFleetColorCover.OriginalAt G a,
              x ∈ I j ∧ c x = b)}) =
      _root_.Fintype.card (_root_.MathFleetColorCover.CloneAt G a) :=
  _root_.MathFleetColorCover.tau_base_eq_clone_card_of_literal_minimum
    G a hk htriangle hnot horder

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

theorem literal_cover_budget_iff
    {k : _root_.Nat}
    (hk : 0 < k)
    (weight budget : _root_.Nat) :
    weight *
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1}) ≤ budget ↔
      ∃ n r : _root_.Nat, ∃ F : _root_.SimpleGraph (_root_.Fin n),
        F.CliqueFree 3 ∧
          F.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) ∧
            (∃ I : _root_.Fin r → _root_.Set (_root_.Fin n),
              (∀ j, F.IsIndepSet (I j)) ∧
              (∀ c : F.Coloring (_root_.Fin (k + 1)),
                ∀ a : _root_.Fin (k + 1),
                ∃ j, ∀ b : _root_.Fin (k + 1), b ≠ a →
                  ∃ x : _root_.Fin n, x ∈ I j ∧ c x = b)) ∧
              weight * (n + r + 1) ≤ budget :=
  _root_.MathFleetColorCover.literal_cover_budget_iff hk weight budget

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_blowup_guard v_blowup_guard

theorem independent_cover_comap_iff_of_surjective
    {V : Type u_blowup_guard}
    {W : Type v_blowup_guard}
    (G : _root_.SimpleGraph V)
    (p : W → V)
    (hp : _root_.Function.Surjective p)
    (k m : _root_.Nat) :
    (∃ I : _root_.Fin m → _root_.Set W,
      (∀ j, (G.comap p).IsIndepSet (I j)) ∧
      (∀ c : (G.comap p).Coloring (_root_.Fin k),
        ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : W, x ∈ I j ∧ c x = b)) ↔
      (∃ I : _root_.Fin m → _root_.Set V,
        (∀ j, G.IsIndepSet (I j)) ∧
        (∀ c : G.Coloring (_root_.Fin k),
          ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :=
  _root_.MathFleetColorCover.independent_cover_comap_iff_of_surjective
    G p hp k m

theorem tau_comap_eq_of_surjective
    {V : Type u_blowup_guard}
    {W : Type v_blowup_guard}
    (G : _root_.SimpleGraph V)
    (p : W → V)
    (hp : _root_.Function.Surjective p)
    (k : _root_.Nat) :
    (_root_.InfSet.sInf {m : _root_.Nat |
      ∃ I : _root_.Fin m → _root_.Set W,
        (∀ j, (G.comap p).IsIndepSet (I j)) ∧
        (∀ c : (G.comap p).Coloring (_root_.Fin k),
          ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : W, x ∈ I j ∧ c x = b)}) =
      (_root_.InfSet.sInf {m : _root_.Nat |
        ∃ I : _root_.Fin m → _root_.Set V,
          (∀ j, G.IsIndepSet (I j)) ∧
          (∀ c : G.Coloring (_root_.Fin k),
            ∀ a : _root_.Fin k,
            ∃ j, ∀ b : _root_.Fin k, b ≠ a →
              ∃ x : V, x ∈ I j ∧ c x = b)}) :=
  _root_.MathFleetColorCover.tau_comap_eq_of_surjective G p hp k

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_isolated_guard v_isolated_guard

theorem independent_cover_isolated_extension_iff
    {V : Type u_isolated_guard}
    (G : _root_.SimpleGraph V)
    (W : Type v_isolated_guard)
    (k m : _root_.Nat) :
    (∃ I : _root_.Fin m → _root_.Set (_root_.Sum V W),
      (∀ j, (_root_.MathFleetColorCover.isolatedExtension G W).IsIndepSet (I j)) ∧
      (∀ c : (_root_.MathFleetColorCover.isolatedExtension G W).Coloring
          (_root_.Fin k),
        ∀ a : _root_.Fin k,
        ∃ j, ∀ b : _root_.Fin k, b ≠ a →
          ∃ x : _root_.Sum V W, x ∈ I j ∧ c x = b)) ↔
      (∃ I : _root_.Fin m → _root_.Set V,
        (∀ j, G.IsIndepSet (I j)) ∧
        (∀ c : G.Coloring (_root_.Fin k),
          ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :=
  _root_.MathFleetColorCover.independent_cover_isolated_extension_iff G W k m

theorem tau_isolated_extension
    {V : Type u_isolated_guard}
    (G : _root_.SimpleGraph V)
    (W : Type v_isolated_guard)
    (k : _root_.Nat) :
    (_root_.InfSet.sInf {m : _root_.Nat |
      ∃ I : _root_.Fin m → _root_.Set (_root_.Sum V W),
        (∀ j, (_root_.MathFleetColorCover.isolatedExtension G W).IsIndepSet (I j)) ∧
        (∀ c : (_root_.MathFleetColorCover.isolatedExtension G W).Coloring
            (_root_.Fin k),
          ∀ a : _root_.Fin k,
          ∃ j, ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : _root_.Sum V W, x ∈ I j ∧ c x = b)}) =
      (_root_.InfSet.sInf {m : _root_.Nat |
        ∃ I : _root_.Fin m → _root_.Set V,
          (∀ j, G.IsIndepSet (I j)) ∧
          (∀ c : G.Coloring (_root_.Fin k),
            ∀ a : _root_.Fin k,
            ∃ j, ∀ b : _root_.Fin k, b ≠ a →
              ∃ x : V, x ∈ I j ∧ c x = b)}) :=
  _root_.MathFleetColorCover.tau_isolated_extension G W k

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_deletion_guard

theorem colorable_succ_of_independent_complement
    {V : Type u_deletion_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    {k : _root_.Nat}
    (hS : G.IsIndepSet S)
    (hc : (G.induce Sᶜ).Colorable k) :
    G.Colorable (k + 1) :=
  _root_.MathFleetColorCover.colorable_succ_of_independent_complement G S hS hc

theorem not_colorable_independent_complement
    {V : Type u_deletion_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    (k : _root_.Nat)
    (hS : G.IsIndepSet S)
    (hnot : ¬ G.Colorable (k + 1)) :
    ¬ (G.induce Sᶜ).Colorable k :=
  _root_.MathFleetColorCover.not_colorable_independent_complement G S k hS hnot

theorem literal_minimum_le_card_independent_complement
    {V : Type u_deletion_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype {x : V // x ∉ S}]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hS : G.IsIndepSet S)
    (hnot : ¬ G.Colorable (k + 1)) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧
          H.chromaticNumber = (k : ℕ∞) + 1}) ≤
      _root_.Fintype.card {x : V // x ∉ S} :=
  _root_.MathFleetColorCover.literal_minimum_le_card_independent_complement
    G S hk htriangle hS hnot

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_incidence_guard v_incidence_guard

theorem independent_cover_independent_set_bound
    {V : Type u_incidence_guard}
    {J : Type v_incidence_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : G.IsIndepSet S) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + _root_.Nat.card S ≤
      _root_.Fintype.card V + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_independent_set_bound
    G I S hk htriangle hI hcover hS

theorem independent_cover_incidence_bound
    {V : Type u_incidence_guard}
    {J : Type v_incidence_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : G.IsIndepSet S) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + _root_.Nat.card S ≤
      _root_.Fintype.card V +
        _root_.Nat.card {j : J // (I j ∩ S).Nonempty} + 1 :=
  _root_.MathFleetColorCover.independent_cover_incidence_bound
    G I S hk htriangle hI hcover hS

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_incidence_guard v_incidence_guard

theorem independent_cover_excess_bound
    {V : Type u_incidence_guard}
    {J : Type v_incidence_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : G.IsIndepSet S)
    (horder :
      _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    _root_.Nat.card S ≤ t + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_excess_bound
    G I S hk htriangle hI hcover hS horder

theorem independent_cover_incidence_excess_bound
    {V : Type u_incidence_guard}
    {J : Type v_incidence_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : G.IsIndepSet S)
    (horder :
      _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    _root_.Nat.card S ≤
      t + _root_.Nat.card {j : J // (I j ∩ S).Nonempty} + 1 :=
  _root_.MathFleetColorCover.independent_cover_incidence_excess_bound
    G I S hk htriangle hI hcover hS horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_degree_guard v_degree_guard

theorem literal_minimum_add_neighbor_card_le
    {V : Type u_degree_guard}
    (G : _root_.SimpleGraph V)
    (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1)) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
      _root_.Nat.card (G.neighborSet a) + 1 ≤ _root_.Fintype.card V :=
  _root_.MathFleetColorCover.literal_minimum_add_neighbor_card_le
    G a hk htriangle hnot

theorem independent_cover_original_incidence_bound
    {V : Type u_degree_guard}
    {J : Type v_degree_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (x : V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ index : J, G.IsIndepSet (I index))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ index : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ v : V, v ∈ I index ∧ c v = b) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
      _root_.Nat.card (G.neighborSet x) +
        _root_.Nat.card {j : J // x ∈ I j} ≤
          _root_.Fintype.card V + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_original_incidence_bound
    G I x hk htriangle hI hcover

theorem independent_cover_neighborhood_size_bound
    {V : Type u_degree_guard}
    {J : Type v_degree_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (j : J)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ index : J, G.IsIndepSet (I index))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ index : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ v : V, v ∈ I index ∧ c v = b) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
      _root_.Nat.card (I j) + 1 ≤
        _root_.Fintype.card V + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_neighborhood_size_bound
    G I j hk htriangle hI hcover

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_degree_excess_guard v_degree_excess_guard

theorem independent_cover_original_incidence_excess_bound
    {V : Type u_degree_excess_guard}
    {J : Type v_degree_excess_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (x : V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ index : J, G.IsIndepSet (I index))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ index : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ v : V, v ∈ I index ∧ c v = b)
    (horder :
      _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    _root_.Nat.card (G.neighborSet x) +
      _root_.Nat.card {j : J // x ∈ I j} ≤
        t + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_original_incidence_excess_bound
    G I x hk htriangle hI hcover horder

theorem independent_cover_neighborhood_excess_bound
    {V : Type u_degree_excess_guard}
    {J : Type v_degree_excess_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (j : J)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ index : J, G.IsIndepSet (I index))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ index : J, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ v : V, v ∈ I index ∧ c v = b)
    (horder :
      _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    _root_.Nat.card (I j) + 1 ≤ t + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_neighborhood_excess_bound
    G I j hk htriangle hI hcover horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_private_guard

theorem minimum_cover_private_requirement
    {V : Type u_private_guard}
    (G : _root_.SimpleGraph V)
    (k : _root_.Nat)
    (I : _root_.Fin (_root_.MathFleetColorCover.tau G k) → _root_.Set V)
    (hI : ∀ i : _root_.Fin (_root_.MathFleetColorCover.tau G k),
      G.IsIndepSet (I i))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ i : _root_.Fin (_root_.MathFleetColorCover.tau G k),
          ∀ b : _root_.Fin k, b ≠ a →
            ∃ x : V, x ∈ I i ∧ c x = b)
    (j : _root_.Fin (_root_.MathFleetColorCover.tau G k)) :
    ∃ c : G.Coloring (_root_.Fin k), ∃ a : _root_.Fin k,
      ∀ i : _root_.Fin (_root_.MathFleetColorCover.tau G k),
        (∀ b : _root_.Fin k, b ≠ a →
          ∃ x : V, x ∈ I i ∧ c x = b) ↔ i = j :=
  _root_.MathFleetColorCover.minimum_cover_private_requirement G k I hI hcover j

theorem palette_le_card_add_one_of_hits_except
    {V : Type u_private_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    {k : _root_.Nat}
    (c : G.Coloring (_root_.Fin k))
    (a : _root_.Fin k)
    (hhit : ∀ b : _root_.Fin k, b ≠ a →
      ∃ x : V, x ∈ S ∧ c x = b) :
    k ≤ _root_.Nat.card S + 1 :=
  _root_.MathFleetColorCover.palette_le_card_add_one_of_hits_except G S c a hhit

theorem minimum_cover_neighborhood_size
    {V : Type u_private_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    (k : _root_.Nat)
    (I : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1)) → _root_.Set V)
    (hI : ∀ i : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1)),
      G.IsIndepSet (I i))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ i : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1)),
          ∀ b : _root_.Fin (k + 1), b ≠ a →
            ∃ x : V, x ∈ I i ∧ c x = b)
    (j : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1))) :
    k ≤ _root_.Nat.card (I j) :=
  _root_.MathFleetColorCover.minimum_cover_neighborhood_size G k I hI hcover j

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

open scoped BigOperators

universe u_sum_guard v_sum_guard

theorem sum_cover_incidence_eq_sum_neighborhood_card
    {V : Type u_sum_guard}
    {J : Type v_sum_guard}
    (I : J → _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J] :
    (∑ x : V, _root_.Nat.card {j : J // x ∈ I j}) =
      ∑ j : J, _root_.Nat.card (I j) :=
  _root_.MathFleetColorCover.sum_cover_incidence_eq_sum_neighborhood_card I

theorem independent_cover_total_incidence_excess_bound
    {V : Type u_sum_guard}
    {J : Type v_sum_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (horder : _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    (∑ x : V, _root_.Nat.card (G.neighborSet x)) +
      (∑ j : J, _root_.Nat.card (I j)) ≤
        _root_.Fintype.card V * (t + _root_.Fintype.card J) :=
  _root_.MathFleetColorCover.independent_cover_total_incidence_excess_bound
    G I hk htriangle hI hcover horder

theorem minimum_cover_total_degree_excess_bound
    {V : Type u_sum_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    {k t : _root_.Nat}
    (I : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1)) → _root_.Set V)
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : _root_.Fin (_root_.MathFleetColorCover.tau G (k + 1)),
      G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
        ∃ j, ∀ b : _root_.Fin (k + 1), b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b)
    (horder : _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    (∑ x : V, _root_.Nat.card (G.neighborSet x)) +
      _root_.MathFleetColorCover.tau G (k + 1) * k ≤
        _root_.Fintype.card V * (t + _root_.MathFleetColorCover.tau G (k + 1)) :=
  _root_.MathFleetColorCover.minimum_cover_total_degree_excess_bound
    G I hk htriangle hI hcover horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_edge_guard

theorem tau_edge_density_excess_bound
    {V : Type u_edge_guard}
    (G : _root_.SimpleGraph V)
    [_root_.Fintype V]
    {k t : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞) + 1)
    (horder : _root_.Fintype.card V =
        (_root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) + t) :
    2 * _root_.Nat.card G.edgeSet +
      _root_.MathFleetColorCover.tau G (k + 1) * k ≤
        _root_.Fintype.card V * (t + _root_.MathFleetColorCover.tau G (k + 1)) :=
  _root_.MathFleetColorCover.tau_edge_density_excess_bound
    G hk htriangle hchromatic horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_shape_guard v_shape_guard

theorem independent_cover_complement_shape_bound
    {V : Type u_shape_guard}
    {J : Type v_shape_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k b : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
          ∃ j : J, ∀ d : _root_.Fin (k + 1), d ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = d)
    (hS : G.IsIndepSet S)
    (hshape : _root_.Fintype.card V =
      _root_.Nat.card S + _root_.Fintype.card J + b) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) ≤
      2 * _root_.Fintype.card J + b :=
  _root_.MathFleetColorCover.independent_cover_complement_shape_bound
    G I S hk htriangle hI hcover hS hshape

theorem independent_cover_extra_vertices_order_bound
    {V : Type u_shape_guard}
    {J : Type v_shape_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (S : _root_.Set V)
    [_root_.Fintype V]
    [_root_.Fintype J]
    {k n b : _root_.Nat}
    (H : _root_.SimpleGraph (_root_.Fin n))
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (k + 1)),
        ∀ a : _root_.Fin (k + 1),
          ∃ j : J, ∀ d : _root_.Fin (k + 1), d ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = d)
    (hS : G.IsIndepSet S)
    (hHtriangle : H.CliqueFree 3)
    (hHchromatic : H.chromaticNumber = (k : ℕ∞) + 1)
    (horder : _root_.Fintype.card V = n + b)
    (hpartition : n = _root_.Nat.card S + _root_.Fintype.card J) :
    3 * (_root_.InfSet.sInf {m : _root_.Nat |
      ∃ K : _root_.SimpleGraph (_root_.Fin m),
        K.CliqueFree 3 ∧ K.chromaticNumber = (k : ℕ∞) + 1}) + b + 2 ≤
      2 * (_root_.Fintype.card V + _root_.Fintype.card J + 1) :=
  _root_.MathFleetColorCover.independent_cover_extra_vertices_order_bound
    G I S H hk htriangle hI hcover hS hHtriangle hHchromatic horder hpartition

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_three_core_guard

theorem partial_clone_three_normalized_extension
    {V : Type u_three_core_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    (c : G.Coloring (_root_.Fin 3))
    (d : {x : V // x ∉ S} → _root_.Fin 3)
    (hT : G.IsIndepSet
      {v : V | v ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v s})
    (hScolor : ∀ s : V, s ∈ S → c s ≠ 2)
    (hapex : ∀ v : {x : V // x ∉ S}, d v ≠ 0)
    (hold : ∀ v : {x : V // x ∉ S}, ∀ x : V, G.Adj v.val x → d v ≠ c x)
    (hnew : ∀ v : {x : V // x ∉ S},
      (v.val ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v.val s) → d v ≠ 2) :
    ∃ f : (G.induce {x : V | x ∉ S}).Coloring (_root_.Fin 2),
      ∀ v : {x : V // x ∉ S},
        (v.val ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v.val s) → f v = 0 :=
  _root_.MathFleetColorCover.partial_clone_three_normalized_extension
    G S c d hT hScolor hapex hold hnew

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_three_colors_guard

theorem partial_clone_three_extension_of_colors
    {V : Type u_three_colors_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    (hchromatic : G.chromaticNumber = (3 : ℕ∞))
    (c : G.Coloring (_root_.Fin 3))
    (d : {x : V // x ∉ S} → _root_.Fin 3)
    (a z : _root_.Fin 3)
    (hT : G.IsIndepSet
      {v : V | v ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v s})
    (hScolor : ∀ s : V, s ∈ S → c s ≠ z)
    (hapex : ∀ v : {x : V // x ∉ S}, d v ≠ a)
    (hold : ∀ v : {x : V // x ∉ S}, ∀ x : V, G.Adj v.val x → d v ≠ c x)
    (hnew : ∀ v : {x : V // x ∉ S},
      (v.val ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v.val s) → d v ≠ z) :
    ∃ f : (G.induce {x : V | x ∉ S}).Coloring (_root_.Fin 2),
      ∀ v : {x : V // x ∉ S},
        (v.val ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v.val s) → f v = 0 :=
  _root_.MathFleetColorCover.partial_clone_three_extension_of_colors
    G S hchromatic c d a z hT hScolor hapex hold hnew

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_partial_guard

/-- Independent expected base: none is adjacent exactly to S. -/
def partialBaseForGuard
    {V : Type u_partial_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V) : _root_.SimpleGraph (_root_.Option V) where
  Adj := fun x y => match x, y with
    | some v, some w => G.Adj v w
    | none, some w => w ∈ S
    | some v, none => v ∈ S
    | none, none => False
  symm := ⟨by
    rintro (_ | v) (_ | w) h
    · exact False.elim h
    · exact h
    · exact h
    · exact G.adj_symm h⟩
  loopless := ⟨by
    rintro (_ | v) h
    · exact h
    · exact G.loopless.irrefl v h⟩

/-- Independent expected output, using the previously checked extension. -/
def partialOutputForGuard
    {V : Type u_partial_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V) :
    _root_.SimpleGraph (_root_.Option V ⊕ _root_.Option {x : V // x ∉ S}) :=
  _root_.MathFleetColorCover.extension
    (_root_.MathFleetColorCoverAudit.partialBaseForGuard G S)
    (fun v : {x : V // x ∉ S} => fun x : _root_.Option V =>
      match x with
      | none => v.val ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v.val s
      | some w => G.Adj v.val w)

theorem partial_clone_colorable_three_iff
    {V : Type u_partial_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    (hchromatic : G.chromaticNumber = (3 : ℕ∞))
    (hS : G.IsIndepSet S)
    (hT : G.IsIndepSet
      {v : V | v ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v s}) :
    (_root_.MathFleetColorCoverAudit.partialOutputForGuard G S).Colorable 3 ↔
      ∃ f : (G.induce {x : V | x ∉ S}).Coloring (_root_.Fin 2),
        ∀ v : {x : V // x ∉ S},
          (v.val ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v.val s) → f v = 0 :=
  _root_.MathFleetColorCover.partial_clone_colorable_three_iff
    G S hchromatic hS hT

theorem partial_clone_colorable_succ
    {V : Type u_partial_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    {k : _root_.Nat}
    (hc : G.Colorable k) :
    (_root_.MathFleetColorCoverAudit.partialOutputForGuard G S).Colorable (k + 1) :=
  _root_.MathFleetColorCover.partial_clone_colorable_succ G S hc

theorem partial_clone_cliqueFree_three
    {V : Type u_partial_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    (htriangle : G.CliqueFree 3)
    (hS : G.IsIndepSet S) :
    (_root_.MathFleetColorCoverAudit.partialOutputForGuard G S).CliqueFree 3 :=
  _root_.MathFleetColorCover.partial_clone_cliqueFree_three G S htriangle hS

theorem partial_clone_chromaticNumber_four_iff
    {V : Type u_partial_guard}
    (G : _root_.SimpleGraph V)
    (S : _root_.Set V)
    (hchromatic : G.chromaticNumber = (3 : ℕ∞))
    (hS : G.IsIndepSet S)
    (hT : G.IsIndepSet
      {v : V | v ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v s}) :
    (_root_.MathFleetColorCoverAudit.partialOutputForGuard G S).chromaticNumber =
        (3 : ℕ∞) + 1 ↔
      ¬ ∃ f : (G.induce {x : V | x ∉ S}).Coloring (_root_.Fin 2),
        ∀ v : {x : V // x ∉ S},
          (v.val ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v.val s) → f v = 0 :=
  _root_.MathFleetColorCover.partial_clone_chromaticNumber_four_iff
    G S hchromatic hS hT

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_certificate_guard v_certificate_guard
universe w_certificate_guard z_certificate_guard

theorem card_le_cover_of_exclusive_requirements
    {V : Type u_certificate_guard}
    {J : Type v_certificate_guard}
    {K : Type w_certificate_guard}
    {L : Type z_certificate_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (M : L → _root_.Set V)
    [_root_.Fintype J]
    [_root_.Fintype K]
    (q : _root_.Nat)
    (c : K → G.Coloring (_root_.Fin q))
    (a : K → _root_.Fin q)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (_root_.Fin q), ∀ apex : _root_.Fin q,
        ∃ j : J, ∀ b : _root_.Fin q, b ≠ apex →
          ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : _root_.Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hexclusive :
      ∀ l : L, ∀ p r : K,
        (∀ b : _root_.Fin q, b ≠ a p → ∃ x : V, x ∈ M l ∧ c p x = b) →
        (∀ b : _root_.Fin q, b ≠ a r → ∃ x : V, x ∈ M l ∧ c r x = b) →
        p = r) :
    _root_.Fintype.card K ≤ _root_.Fintype.card J :=
  _root_.MathFleetColorCover.card_le_cover_of_exclusive_requirements
    G I M q c a hI hcover hcomplete hexclusive

theorem card_le_tau_of_exclusive_requirements
    {V : Type u_certificate_guard}
    {K : Type w_certificate_guard}
    {L : Type z_certificate_guard}
    (G : _root_.SimpleGraph V)
    (q : _root_.Nat)
    (I : _root_.Fin (_root_.MathFleetColorCover.tau G q) → _root_.Set V)
    (M : L → _root_.Set V)
    [_root_.Fintype K]
    (c : K → G.Coloring (_root_.Fin q))
    (a : K → _root_.Fin q)
    (hI : ∀ j : _root_.Fin (_root_.MathFleetColorCover.tau G q),
      G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (_root_.Fin q), ∀ apex : _root_.Fin q,
        ∃ j : _root_.Fin (_root_.MathFleetColorCover.tau G q),
          ∀ b : _root_.Fin q, b ≠ apex →
            ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : _root_.Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hexclusive :
      ∀ l : L, ∀ p r : K,
        (∀ b : _root_.Fin q, b ≠ a p → ∃ x : V, x ∈ M l ∧ c p x = b) →
        (∀ b : _root_.Fin q, b ≠ a r → ∃ x : V, x ∈ M l ∧ c r x = b) →
        p = r) :
    _root_.Fintype.card K ≤ _root_.MathFleetColorCover.tau G q :=
  _root_.MathFleetColorCover.card_le_tau_of_exclusive_requirements
    G q I M c a hI hcover hcomplete hexclusive

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

open scoped BigOperators

universe u_weight_guard v_weight_guard w_weight_guard z_weight_guard

theorem weight_sum_le_cover_mul_capacity
    {V : Type u_weight_guard}
    {J : Type v_weight_guard}
    {K : Type w_weight_guard}
    {L : Type z_weight_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V)
    (M : L → _root_.Set V)
    (A : L → _root_.Finset K)
    [_root_.Fintype J]
    [_root_.Fintype K]
    (weight : K → _root_.Nat)
    (capacity q : _root_.Nat)
    (c : K → G.Coloring (_root_.Fin q))
    (a : K → _root_.Fin q)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (_root_.Fin q), ∀ apex : _root_.Fin q,
        ∃ j : J, ∀ b : _root_.Fin q, b ≠ apex →
          ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : _root_.Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hsupport :
      ∀ l : L, ∀ p : K,
        (∀ b : _root_.Fin q, b ≠ a p →
          ∃ x : V, x ∈ M l ∧ c p x = b) → p ∈ A l)
    (hcapacity : ∀ l : L, (∑ p ∈ A l, weight p) ≤ capacity) :
    (∑ p : K, weight p) ≤ _root_.Fintype.card J * capacity :=
  _root_.MathFleetColorCover.weight_sum_le_cover_mul_capacity
    G I M A weight capacity q c a hI hcover hcomplete hsupport hcapacity

theorem weight_sum_le_tau_mul_capacity
    {V : Type u_weight_guard}
    {K : Type w_weight_guard}
    {L : Type z_weight_guard}
    (G : _root_.SimpleGraph V)
    (q : _root_.Nat)
    (I : _root_.Fin (_root_.MathFleetColorCover.tau G q) → _root_.Set V)
    (M : L → _root_.Set V)
    (A : L → _root_.Finset K)
    [_root_.Fintype K]
    (weight : K → _root_.Nat)
    (capacity : _root_.Nat)
    (c : K → G.Coloring (_root_.Fin q))
    (a : K → _root_.Fin q)
    (hI : ∀ j : _root_.Fin (_root_.MathFleetColorCover.tau G q),
      G.IsIndepSet (I j))
    (hcover :
      ∀ coloring : G.Coloring (_root_.Fin q), ∀ apex : _root_.Fin q,
        ∃ j : _root_.Fin (_root_.MathFleetColorCover.tau G q),
          ∀ b : _root_.Fin q, b ≠ apex →
            ∃ x : V, x ∈ I j ∧ coloring x = b)
    (hcomplete :
      ∀ U : _root_.Set V, G.IsIndepSet U → ∃ l : L, U ⊆ M l)
    (hsupport :
      ∀ l : L, ∀ p : K,
        (∀ b : _root_.Fin q, b ≠ a p →
          ∃ x : V, x ∈ M l ∧ c p x = b) → p ∈ A l)
    (hcapacity : ∀ l : L, (∑ p ∈ A l, weight p) ≤ capacity) :
    (∑ p : K, weight p) ≤ _root_.MathFleetColorCover.tau G q * capacity :=
  _root_.MathFleetColorCover.weight_sum_le_tau_mul_capacity
    G q I M A weight capacity c a hI hcover hcomplete hsupport hcapacity

end MathFleetColorCoverAudit



namespace MathFleetColorCoverAudit

universe u_compression_guard v_compression_guard

theorem injective_of_adj_or_three_edges
    {V : Type u_compression_guard} {W : Type v_compression_guard}
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (hH : H.CliqueFree 3)
    (hpaths : ∀ u v : V, u ≠ v →
      G.Adj u v ∨ ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v)
    (f : V → W)
    (hmap : ∀ u v : V, G.Adj u v → H.Adj (f u) (f v)) :
    _root_.Function.Injective f :=
  _root_.MathFleetColorCover.injective_of_adj_or_three_edges
    G H hH hpaths f hmap

theorem card_le_triangle_free_target_of_adj_or_three_edges
    {V : Type u_compression_guard} {W : Type v_compression_guard}
    [_root_.Fintype V] [_root_.Fintype W]
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (hH : H.CliqueFree 3)
    (hpaths : ∀ u v : V, u ≠ v →
      G.Adj u v ∨ ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v)
    (f : V → W)
    (hmap : ∀ u v : V, G.Adj u v → H.Adj (f u) (f v)) :
    _root_.Fintype.card V ≤ _root_.Fintype.card W :=
  _root_.MathFleetColorCover.card_le_triangle_free_target_of_adj_or_three_edges
    G H hH hpaths f hmap

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_multi_guard v_multi_guard

theorem colorable_add_of_colorable_complement
    {V : Type u_multi_guard}
    (G : _root_.SimpleGraph V) (S : _root_.Set V)
    {p k : _root_.Nat}
    (hS : (G.induce S).Colorable p)
    (hC : (G.induce {x : V | x ∉ S}).Colorable k) :
    G.Colorable (p + k) :=
  _root_.MathFleetColorCover.colorable_add_of_colorable_complement G S hS hC

theorem literal_minimum_le_card_colorable_complement
    {V : Type u_multi_guard}
    (G : _root_.SimpleGraph V) (S : _root_.Set V)
    [_root_.Fintype V] [_root_.Fintype {x : V // x ∉ S}]
    {p k : _root_.Nat}
    (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hS : (G.induce S).Colorable p)
    (hnot : ¬ G.Colorable (p + k)) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) ≤
      _root_.Fintype.card {x : V // x ∉ S} :=
  _root_.MathFleetColorCover.literal_minimum_le_card_colorable_complement
    G S hk htriangle hS hnot

theorem independent_cover_colorable_set_bound
    {V : Type u_multi_guard} {J : Type v_multi_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V) (S : _root_.Set V)
    [_root_.Fintype V] [_root_.Fintype J]
    {p k : _root_.Nat}
    (hp : 0 < p) (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (p + k)),
        ∀ a : _root_.Fin (p + k),
          ∃ j : J, ∀ b : _root_.Fin (p + k), b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : (G.induce S).Colorable p) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) +
        _root_.Nat.card S ≤ _root_.Fintype.card V + _root_.Fintype.card J :=
  _root_.MathFleetColorCover.independent_cover_colorable_set_bound
    G I S hp hk htriangle hI hcover hS

theorem independent_cover_multiclass_shape_bound
    {V : Type u_multi_guard} {J : Type v_multi_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V) (S : _root_.Set V)
    [_root_.Fintype V] [_root_.Fintype J]
    {p k b : _root_.Nat}
    (hp : 0 < p) (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (p + k)),
        ∀ a : _root_.Fin (p + k),
          ∃ j : J, ∀ b : _root_.Fin (p + k), b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : (G.induce S).Colorable p)
    (hshape : _root_.Fintype.card V =
      _root_.Nat.card S + _root_.Fintype.card J + b) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞) + 1}) ≤
      2 * _root_.Fintype.card J + b :=
  _root_.MathFleetColorCover.independent_cover_multiclass_shape_bound
    G I S hp hk htriangle hI hcover hS hshape

theorem independent_cover_multiclass_extra_vertices_order_bound
    {V : Type u_multi_guard} {J : Type v_multi_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V) (S : _root_.Set V)
    [_root_.Fintype V] [_root_.Fintype J]
    {p k n b : _root_.Nat}
    (H : _root_.SimpleGraph (_root_.Fin n))
    (hp : 0 < p) (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (p + k)),
        ∀ a : _root_.Fin (p + k),
          ∃ j : J, ∀ b : _root_.Fin (p + k), b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : (G.induce S).Colorable p)
    (hHtriangle : H.CliqueFree 3)
    (hHchromatic : H.chromaticNumber = ((p + k : _root_.Nat) : ℕ∞))
    (horder : _root_.Fintype.card V = n + b)
    (hpartition : n = _root_.Nat.card S + _root_.Fintype.card J) :
    2 * (_root_.InfSet.sInf {m : _root_.Nat |
      ∃ K : _root_.SimpleGraph (_root_.Fin m),
        K.CliqueFree 3 ∧ K.chromaticNumber = ((p + k : _root_.Nat) : ℕ∞)}) +
      (_root_.InfSet.sInf {m : _root_.Nat |
        ∃ K : _root_.SimpleGraph (_root_.Fin m),
          K.CliqueFree 3 ∧ K.chromaticNumber = (k : ℕ∞) + 1}) + b + 2 ≤
      2 * (_root_.Fintype.card V + _root_.Fintype.card J + 1) :=
  _root_.MathFleetColorCover.independent_cover_multiclass_extra_vertices_order_bound
    G I S H hp hk htriangle hI hcover hS hHtriangle hHchromatic horder hpartition

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_classes_guard

theorem colorable_of_covered_by_independent_classes
    {V : Type u_classes_guard}
    (G : _root_.SimpleGraph V) (S : _root_.Set V)
    {p : _root_.Nat}
    (A : _root_.Fin p → _root_.Set V)
    (hA : ∀ i : _root_.Fin p, G.IsIndepSet (A i))
    (hcovered : ∀ x : V, x ∈ S → ∃ i : _root_.Fin p, x ∈ A i) :
    (G.induce S).Colorable p :=
  _root_.MathFleetColorCover.colorable_of_covered_by_independent_classes
    G S A hA hcovered

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

theorem literal_minimum_succ_le_twice_add_one
    (q : _root_.Nat) (hq : 0 < q) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ G : _root_.SimpleGraph (_root_.Fin n),
        G.CliqueFree 3 ∧ G.chromaticNumber = ((q + 1 : _root_.Nat) : ℕ∞)}) ≤
      2 * (_root_.InfSet.sInf {n : _root_.Nat |
        ∃ G : _root_.SimpleGraph (_root_.Fin n),
          G.CliqueFree 3 ∧ G.chromaticNumber = (q : ℕ∞)}) + 1 :=
  _root_.MathFleetColorCover.literal_minimum_succ_le_twice_add_one q hq

theorem literal_minimum_iterated_doubling
    (q t : _root_.Nat) (hq : 0 < q) :
    (_root_.InfSet.sInf {n : _root_.Nat |
      ∃ G : _root_.SimpleGraph (_root_.Fin n),
        G.CliqueFree 3 ∧ G.chromaticNumber = ((q + t : _root_.Nat) : ℕ∞)}) + 1 ≤
      2 ^ t * ((_root_.InfSet.sInf {n : _root_.Nat |
        ∃ G : _root_.SimpleGraph (_root_.Fin n),
          G.CliqueFree 3 ∧ G.chromaticNumber = (q : ℕ∞)}) + 1) :=
  _root_.MathFleetColorCover.literal_minimum_iterated_doubling q t hq

universe u_barrier_guard v_barrier_guard

theorem independent_cover_bounded_classes_order_bound
    {V : Type u_barrier_guard} {J : Type v_barrier_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V) (S : _root_.Set V)
    [_root_.Fintype V] [_root_.Fintype J]
    {p k n b : _root_.Nat}
    (H : _root_.SimpleGraph (_root_.Fin n))
    (hp : 0 < p) (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (p + k)),
        ∀ a : _root_.Fin (p + k),
          ∃ j : J, ∀ b : _root_.Fin (p + k), b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : (G.induce S).Colorable p)
    (hHtriangle : H.CliqueFree 3)
    (hHchromatic : H.chromaticNumber = ((p + k : _root_.Nat) : ℕ∞))
    (horder : _root_.Fintype.card V = n + b)
    (hpartition : n = _root_.Nat.card S + _root_.Fintype.card J) :
    (2 ^ p + 1) * (_root_.InfSet.sInf {m : _root_.Nat |
      ∃ K : _root_.SimpleGraph (_root_.Fin m),
        K.CliqueFree 3 ∧ K.chromaticNumber = ((p + k : _root_.Nat) : ℕ∞)}) +
      2 ^ (p - 1) * (b + 1) + 1 ≤
      2 ^ p * (_root_.Fintype.card V + _root_.Fintype.card J + 1) :=
  _root_.MathFleetColorCover.independent_cover_bounded_classes_order_bound
    G I S H hp hk htriangle hI hcover hS hHtriangle hHchromatic horder hpartition

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

theorem ratio_parameter_lt_of_integral_barrier
    (B w h M : _root_.Nat)
    (hbarrier : (B + 1) * h + 1 ≤ B * M)
    (htarget : w * M ≤ (w + 1) * h) :
    w < B :=
  _root_.MathFleetColorCover.ratio_parameter_lt_of_integral_barrier
    B w h M hbarrier htarget

universe u_ratio_guard v_ratio_guard

theorem independent_cover_target_ratio_requires_many_classes
    {V : Type u_ratio_guard} {J : Type v_ratio_guard}
    (G : _root_.SimpleGraph V)
    (I : J → _root_.Set V) (S : _root_.Set V)
    [_root_.Fintype V] [_root_.Fintype J]
    {p k n b w : _root_.Nat}
    (H : _root_.SimpleGraph (_root_.Fin n))
    (hp : 0 < p) (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (_root_.Fin (p + k)),
        ∀ a : _root_.Fin (p + k),
          ∃ j : J, ∀ b : _root_.Fin (p + k), b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)
    (hS : (G.induce S).Colorable p)
    (hHtriangle : H.CliqueFree 3)
    (hHchromatic : H.chromaticNumber = ((p + k : _root_.Nat) : ℕ∞))
    (horder : _root_.Fintype.card V = n + b)
    (hpartition : n = _root_.Nat.card S + _root_.Fintype.card J)
    (htarget : w * (_root_.Fintype.card V + _root_.Fintype.card J + 1) ≤
      (w + 1) * (_root_.InfSet.sInf {m : _root_.Nat |
        ∃ K : _root_.SimpleGraph (_root_.Fin m),
          K.CliqueFree 3 ∧ K.chromaticNumber = ((p + k : _root_.Nat) : ℕ∞)})) :
    w < 2 ^ p :=
  _root_.MathFleetColorCover.independent_cover_target_ratio_requires_many_classes
    G I S H hp hk htriangle hI hcover hS hHtriangle hHchromatic horder hpartition htarget

end MathFleetColorCoverAudit
