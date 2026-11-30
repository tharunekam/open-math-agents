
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
