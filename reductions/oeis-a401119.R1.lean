import OMAStatements.S_oeis_a401119

/-! A separation of the arithmetic enumeration of the classical power orbits from
their positive and negative derivative-moment tests. The four families are the
inverse map, Gold, Kasami and Bracken–Leander, including Frobenius rotations and
compositional inverses. Numeric exponents are taken modulo 2^n−1. -/

namespace OMA.R_oeis_a401119_R1

open Classical OMA.S_oeis_a401119
open scoped BigOperators

/-- Universal moment criterion for finite binary fields, valid at each nonzero increment. -/
def H1 : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Fintype K] (d : ℕ)
    (a : K) (_ : a ≠ 0),
    (let m : K → ℤ := fun b => (Set.ncard {x : K | (x+a)^d+x^d=b} : ℤ);
    (∑ b, (m b)^3) + 8*(∑ b, m b) = 6*(∑ b, (m b)^2)) ↔
      ∀ b : K, Set.ncard {x : K | (x+a)^d+x^d=b} ≤ 4

/-- Count the explicit orbit sets by modular arithmetic and cyclic digit patterns. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → Even n →
    let inv := fun d : ℕ => ((d : ZMod (2^n-1))⁻¹).val
    let I := (Finset.range n).filter (fun k => Nat.gcd n k=2)
    let G := I.image (fun k => orbit n (2^k+1))
    let T := I.image (fun k => orbit n (2^(2*k)-2^k+1))
    let b := 2^(2*(n/4))+2^(n/4)+1
    let S : Finset (Finset ℕ) := if n%4=2 then
        insert (orbit n (2^n-2)) ((G ∪ G.image (fun s => s.image inv)) ∪ (T ∪ T.image (fun s => s.image inv)))
      else if n%8=4 then {orbit n b, orbit n (inv b), orbit n (2^n-2)} else {orbit n (2^n-2)}
    S.card = (if n%4=2 then 2*Nat.totient (n/2)+1 else if n%8=4 then 3 else 1)

/-- Each listed orbit contains a unit attaining four with zero excess moment
at every nonzero increment. -/
def H3 : Prop := ∀ n : ℕ, 12 ≤ n → Even n →
    letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
    let inv := fun d : ℕ => ((d : ZMod (2^n-1))⁻¹).val
    let I := (Finset.range n).filter (fun k => Nat.gcd n k=2)
    let G := I.image (fun k => orbit n (2^k+1))
    let T := I.image (fun k => orbit n (2^(2*k)-2^k+1))
    let b := 2^(2*(n/4))+2^(n/4)+1
    let S : Finset (Finset ℕ) := if n%4=2 then
        insert (orbit n (2^n-2)) ((G ∪ G.image (fun s => s.image inv)) ∪ (T ∪ T.image (fun s => s.image inv)))
      else if n%8=4 then {orbit n b, orbit n (inv b), orbit n (2^n-2)} else {orbit n (2^n-2)}
    ∀ s ∈ S, ∃ d ∈ Finset.Icc 1 (2^n-2), Nat.gcd d (2^n-1)=1 ∧ orbit n d=s ∧
      (∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
        4 ≤ Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b}) ∧
      ∀ a : GaloisField 2 n, a ≠ 0 → (let m : GaloisField 2 n → ℤ := fun b => (Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} : ℤ);
        (∑ b, (m b)^3) + 8*(∑ b, m b) = 6*(∑ b, (m b)^2))

/-- A nonstandard unit reaching four must have a moment defect somewhere. -/
def H4 : Prop := ∀ n : ℕ, 12 ≤ n → Even n →
    letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
    let inv := fun d : ℕ => ((d : ZMod (2^n-1))⁻¹).val
    let I := (Finset.range n).filter (fun k => Nat.gcd n k=2)
    let G := I.image (fun k => orbit n (2^k+1))
    let T := I.image (fun k => orbit n (2^(2*k)-2^k+1))
    let b := 2^(2*(n/4))+2^(n/4)+1
    let S : Finset (Finset ℕ) := if n%4=2 then
        insert (orbit n (2^n-2)) ((G ∪ G.image (fun s => s.image inv)) ∪ (T ∪ T.image (fun s => s.image inv)))
      else if n%8=4 then {orbit n b, orbit n (inv b), orbit n (2^n-2)} else {orbit n (2^n-2)}
    ∀ d ∈ Finset.Icc 1 (2^n-2), Nat.gcd d (2^n-1)=1 → orbit n d ∉ S →
      (∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
        4 ≤ Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b}) →
      ∃ a : GaloisField 2 n, a ≠ 0 ∧ ¬(let m : GaloisField 2 n → ℤ := fun b => (Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} : ℤ);
        (∑ b, (m b)^3) + 8*(∑ b, m b) = 6*(∑ b, (m b)^2))

section

private theorem card_le_uniformity (n d : ℕ) (a b : GaloisField 2 n) (ha : a ≠ 0) :
    Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} ≤ diffUnif n d := by
  unfold diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

private theorem uniformity_le (n d c : ℕ)
    (h : ∀ a : GaloisField 2 n, a ≠ 0 → ∀ b : GaloisField 2 n,
      Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} ≤ c) :
    diffUnif n d ≤ c := by
  unfold diffUnif
  apply csSup_le
  · exact ⟨_, 1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    exact h a ha b

private theorem four_attained (n d : ℕ) (hu : diffUnif n d = 4) :
    ∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
      4 ≤ Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} := by
  by_contra hnone
  have hsmall : diffUnif n d ≤ 3 := by
    apply uniformity_le
    intro a ha b
    by_contra hlt
    exact hnone ⟨a, ha, b, by omega⟩
  omega

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a401119.main := by
  intro h1 h2 h3 h4 n hn he
  classical
  letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  let inv := fun d : ℕ => ((d : ZMod (2^n-1))⁻¹).val
  let I := (Finset.range n).filter (fun k => Nat.gcd n k=2)
  let G := I.image (fun k => orbit n (2^k+1))
  let T := I.image (fun k => orbit n (2^(2*k)-2^k+1))
  let b := 2^(2*(n/4))+2^(n/4)+1
  let S : Finset (Finset ℕ) := if n%4=2 then
        insert (orbit n (2^n-2)) ((G ∪ G.image (fun s => s.image inv)) ∪ (T ∪ T.image (fun s => s.image inv)))
    else if n%8=4 then {orbit n b, orbit n (inv b), orbit n (2^n-2)} else {orbit n (2^n-2)}
  let mom (d : ℕ) (a : GaloisField 2 n) : Prop := let m : GaloisField 2 n → ℤ := fun b => (Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} : ℤ);
    (∑ b, (m b)^3) + 8*(∑ b, m b) = 6*(∑ b, (m b)^2)
  have bridge (d : ℕ) (a : GaloisField 2 n) (ha : a ≠ 0) :
      mom d a ↔ ∀ b : GaloisField 2 n,
        Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} ≤ 4 := h1 _ d a ha
  let admiss := ((Finset.Icc 1 (2^n-2)).filter
    (fun d => Nat.gcd d (2^n-1)=1 ∧ diffUnif n d=4)).image (orbit n)
  have cover : admiss ⊆ S := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hd, hu, heq⟩ := Finset.mem_filter.mp hd
    by_contra hnstd
    obtain ⟨a, ha, hbad⟩ := h4 n hn he d hd hu hnstd (four_attained n d heq)
    exact hbad ((bridge d a ha).mpr (fun b => (card_le_uniformity n d a b ha).trans heq.le))
  have pos : S ⊆ admiss := by
    intro s hs
    obtain ⟨d, hd, hu, heq, ⟨a, ha, b, hb⟩, hm⟩ := h3 n hn he s hs
    have hv : diffUnif n d=4 := le_antisymm
      (uniformity_le n d 4 (fun u h => (bridge d u h).mp (hm u h)))
      (hb.trans (card_le_uniformity n d a b ha))
    exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hu, hv⟩, heq⟩
  have hc : a n = (if n%4=2 then 2*Nat.totient (n/2)+1 else if n%8=4 then 3 else 1) := by
    change admiss.card = _
    rw [Finset.Subset.antisymm cover pos]
    exact h2 n hn he
  refine ⟨?_,?_,?_⟩
  · intro hr
    simpa only [hr, if_true] using hc
  · intro hr
    have hn4 : n%4≠2 := by omega
    simpa only [hn4,hr,if_false,if_true] using hc
  · intro hr
    have hn4 : n%4≠2 := by omega
    have hn8 : n%8≠4 := by omega
    simpa only [hn4,hn8,if_false] using hc

end OMA.R_oeis_a401119_R1
