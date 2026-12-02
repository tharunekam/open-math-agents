import Init

namespace PeggCandidate

/-- Gaussian integers represented by their real and imaginary coefficients. -/
structure Gaussian where
  re : Int
  im : Int
  deriving DecidableEq

def add (a b : Gaussian) : Gaussian := ⟨a.re+b.re, a.im+b.im⟩
def mul (a b : Gaussian) : Gaussian :=
  ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩
def one : Gaussian := ⟨1,0⟩
def pow (a : Gaussian) : Nat → Gaussian
  | 0 => one
  | n+1 => mul (pow a n) a
def norm (a : Gaussian) : Int := a.re*a.re+a.im*a.im

/-- The Bézout criterion for two Gaussian integers to be coprime. -/
def Coprime (a b : Gaussian) : Prop :=
  ∃ u v : Gaussian, add (mul u a) (mul v b) = one

def X : Gaussian := ⟨0,26823⟩
def Y : Gaussian := ⟨1451071247740792,-1451071247740792⟩
def Z : Gaussian := ⟨0,24216156455⟩

theorem coprimeXY : Coprime X Y :=
  ⟨⟨0,-379227135169927⟩,⟨-3505,-3505⟩,rfl⟩

theorem coprimeXZ : Coprime X Z :=
  ⟨⟨0,3874873933⟩,⟨0,-4292⟩,rfl⟩

theorem coprimeYZ : Coprime Y Z :=
  ⟨⟨7010633504,7010633504⟩,⟨0,840176988863337⟩,rfl⟩

theorem x_seventh : pow X 7 = ⟨0,-9989677021949269243835780321847⟩ := rfl
theorem y_square : pow Y 2 = ⟨0,-4211215532040037903928041574528⟩ := rfl
theorem z_cube : pow Z 3 = ⟨0,-14200892553989307147763821896375⟩ := rfl

theorem identity : add (pow X 7) (pow Y 2) = pow Z 3 := by
  rw [x_seventh,y_square,z_cube]
  rfl

/-- The complete arithmetic conditions for this specified primitive identity.
The integer exponent inequality is the cross-multiplied reciprocal-sum bound. -/
theorem primitive_identity :
    add (pow X 7) (pow Y 2) = pow Z 3 ∧
    Coprime X Y ∧ Coprime X Z ∧ Coprime Y Z ∧
    1 < norm X ∧ 1 < norm Y ∧ 1 < norm Z ∧
    (7*2 + 7*3 + 2*3 : Nat) < 7*2*3 :=
  ⟨identity,coprimeXY,coprimeXZ,coprimeYZ,by decide,by decide,by decide,by decide⟩


/-- The tuple (x,y,z | p,q,r) in the source proposal. -/
structure Display where
  x : Gaussian
  y : Gaussian
  z : Gaussian
  p : Nat
  q : Nat
  r : Nat

def neg (g : Gaussian) : Gaussian := ⟨-g.re,-g.im⟩

def signedTerms (d : Display) : List Gaussian :=
  [pow d.x d.p, pow d.y d.q, neg (pow d.z d.r)]

def known : List Display :=
  [⟨⟨8,5⟩, ⟨5,3⟩, ⟨1,2⟩, 2, 3, 7⟩,
    ⟨⟨20,9⟩, ⟨1,8⟩, ⟨1,1⟩, 2, 3, 15⟩,
    ⟨⟨0,5⟩, ⟨0,3⟩, ⟨34,-34⟩, 3, 7, 2⟩,
    ⟨⟨49,306⟩, ⟨1,2⟩, ⟨27,37⟩, 2, 7, 3⟩,
    ⟨⟨44,83⟩, ⟨31,39⟩, ⟨5,2⟩, 2, 3, 7⟩,
    ⟨⟨19,36⟩, ⟨1,-1⟩, ⟨9,8⟩, 2, 13, 3⟩,
    ⟨⟨2,1⟩, ⟨1,1⟩, ⟨5,4⟩, 4, 9, 2⟩,
    ⟨⟨-2,1⟩, ⟨-2,-1⟩, ⟨1,1⟩, 3, 3, 4⟩,
    ⟨⟨238,72⟩, ⟨7,6⟩, ⟨7347,-1240⟩, 3, 8, 2⟩,
    ⟨⟨0,3⟩, ⟨2761,-2761⟩, ⟨0,239⟩, 13, 2, 3⟩,
    ⟨⟨0,2797⟩, ⟨0,13⟩, ⟨75090,-75090⟩, 3, 9, 2⟩,
    ⟨⟨2,0⟩, ⟨7,0⟩, ⟨3,0⟩, 5, 2, 4⟩,
    ⟨⟨13,0⟩, ⟨7,0⟩, ⟨2,0⟩, 2, 3, 9⟩,
    ⟨⟨2,0⟩, ⟨17,0⟩, ⟨71,0⟩, 7, 3, 2⟩,
    ⟨⟨3,0⟩, ⟨11,0⟩, ⟨122,0⟩, 5, 4, 2⟩,
    ⟨⟨33,0⟩, ⟨1549034,0⟩, ⟨15613,0⟩, 8, 2, 3⟩,
    ⟨⟨1414,0⟩, ⟨2213459,0⟩, ⟨65,0⟩, 3, 2, 7⟩,
    ⟨⟨9262,0⟩, ⟨15312283,0⟩, ⟨113,0⟩, 3, 2, 7⟩,
    ⟨⟨17,0⟩, ⟨76271,0⟩, ⟨21063928,0⟩, 7, 3, 2⟩,
    ⟨⟨43,0⟩, ⟨96222,0⟩, ⟨30042907,0⟩, 8, 3, 2⟩]

def candidate : Display := ⟨X,Y,Z,7,2,3⟩

inductive QuarterTurn where
  | one | i | negOne | negI

def rotate : QuarterTurn → Gaussian → Gaussian
  | .one, z => z
  | .i, z => ⟨-z.im, z.re⟩
  | .negOne, z => ⟨-z.re,-z.im⟩
  | .negI, z => ⟨z.im,-z.re⟩

def orient (u : QuarterTurn) (conjugate : Bool) (z : Gaussian) : Gaussian :=
  rotate u (if conjugate then ⟨z.re,-z.im⟩ else z)

/-- One common Gaussian unit, optional simultaneous conjugation, and permutation. -/
def SameClass (a b : Display) : Prop :=
  ∃ u c, ((signedTerms a).map (orient u c)).Perm (signedTerms b)

theorem norm_orient (u : QuarterTurn) (c : Bool) (z : Gaussian) :
    norm (orient u c z) = norm z := by
  cases u <;> cases c <;> simp [orient,rotate,norm,Int.neg_mul_neg,Int.add_comm]

def threshold : Int := 10^40

theorem old_small :
    (known.flatMap signedTerms).all (fun t => decide (norm t < threshold)) = true := by
  decide

theorem candidate_large : threshold ≤ norm (pow X 7) := by decide

theorem outside_all_twenty :
    ∀ b ∈ known, ¬ SameClass candidate b := by
  intro b hb heq
  obtain ⟨u,c,hperm⟩ := heq
  have hfirst : pow X 7 ∈ signedTerms candidate := by simp [candidate,signedTerms]
  have hmem : orient u c (pow X 7) ∈ (signedTerms candidate).map (orient u c) :=
    List.mem_map.mpr ⟨_,hfirst,rfl⟩
  have hold : orient u c (pow X 7) ∈ known.flatMap signedTerms :=
    List.mem_flatMap.mpr ⟨b,hb,hperm.mem_iff.mp hmem⟩
  have hsmall : norm (orient u c (pow X 7)) < threshold :=
    of_decide_eq_true ((List.all_eq_true.mp old_small) _ hold)
  rw [norm_orient] at hsmall
  exact (Int.not_lt_of_ge candidate_large) hsmall

/-- Divisibility and units in the Gaussian ring, stated using the multiplication above. -/
def Divides (d a : Gaussian) : Prop := ∃ t, a = mul d t
def IsUnit (d : Gaussian) : Prop := ∃ t, mul d t = one

theorem bezout_factor (d a b u v : Gaussian) :
    mul d (add (mul u a) (mul v b)) = add (mul u (mul d a)) (mul v (mul d b)) := by
  cases d; cases a; cases b; cases u; cases v
  simp only [mul,add,Gaussian.mk.injEq]
  constructor <;> grind

theorem coprime_only_unit_divisors {a b : Gaussian} (h : Coprime a b) :
    ∀ d, Divides d a → Divides d b → IsUnit d := by
  obtain ⟨u,v,h⟩ := h
  intro d ha hb
  obtain ⟨a',ha'⟩ := ha
  obtain ⟨b',hb'⟩ := hb
  exact ⟨add (mul u a') (mul v b'), by rw [bezout_factor, ← ha', ← hb',h]⟩

theorem construction_with_exclusion :
    (add (pow X 7) (pow Y 2) = pow Z 3 ∧
     Coprime X Y ∧ Coprime X Z ∧ Coprime Y Z ∧
     1 < norm X ∧ 1 < norm Y ∧ 1 < norm Z ∧
     (7*2 + 7*3 + 2*3 : Nat) < 7*2*3) ∧
    (∀ b ∈ known, ¬ SameClass candidate b) :=
  ⟨primitive_identity,outside_all_twenty⟩

theorem pegg_construction :
    (add (pow X 7) (pow Y 2) = pow Z 3) ∧
    (∀ d, Divides d X → Divides d Y → IsUnit d) ∧
    (∀ d, Divides d X → Divides d Z → IsUnit d) ∧
    (∀ d, Divides d Y → Divides d Z → IsUnit d) ∧
    1 < norm X ∧ 1 < norm Y ∧ 1 < norm Z ∧
    (7*2 + 7*3 + 2*3 : Nat) < 7*2*3 ∧ (∀ b ∈ known, ¬ SameClass candidate b) :=
  ⟨identity,coprime_only_unit_divisors coprimeXY,coprime_only_unit_divisors coprimeXZ,
    coprime_only_unit_divisors coprimeYZ,by decide,by decide,by decide,by decide,
    outside_all_twenty⟩


theorem norm_mul (a b : Gaussian) : norm (mul a b) = norm a * norm b := by
  cases a; cases b
  simp only [norm,mul]
  grind

theorem norm_nonnegative (a : Gaussian) : 0 ≤ norm a := by
  have hn (x : Int) : 0 ≤ x*x := by simpa [Int.pow_succ] using Int.sq_nonneg x
  exact Int.add_nonneg (hn a.re) (hn a.im)

theorem norm_unit {u : Gaussian} (hu : IsUnit u) : norm u = 1 := by
  obtain ⟨v,h⟩ := hu
  apply Int.eq_one_of_mul_eq_one_right (b := norm v) (norm_nonnegative u)
  rw [←norm_mul,h]
  rfl

/-- Here the common multiplier is any ring element possessing a multiplicative inverse. -/
def intrinsicSameClass (a b : Display) : Prop :=
  ∃ u c, IsUnit u ∧
    ((signedTerms a).map (fun z => mul u (orient .one c z))).Perm (signedTerms b)

theorem outside_intrinsic :
    ∀ b ∈ known, ¬intrinsicSameClass candidate b := by
  intro b hb heq
  obtain ⟨u,c,hu,hperm⟩ := heq
  let f := fun t => mul u (orient .one c t)
  have hfirst : pow X 7 ∈ signedTerms candidate := by simp [candidate,signedTerms]
  have hmem : f (pow X 7) ∈ (signedTerms candidate).map f :=
    List.mem_map.mpr ⟨_,hfirst,rfl⟩
  have hold : f (pow X 7) ∈ known.flatMap signedTerms :=
    List.mem_flatMap.mpr ⟨b,hb,hperm.mem_iff.mp hmem⟩
  have hsmall : norm (f (pow X 7)) < threshold :=
    of_decide_eq_true ((List.all_eq_true.mp old_small) _ hold)
  change norm (mul u (orient .one c (pow X 7))) < threshold at hsmall
  rw [norm_mul,norm_unit hu,Int.one_mul,norm_orient] at hsmall
  exact (Int.not_lt_of_ge candidate_large) hsmall

theorem intrinsic_construction :
    (add (pow X 7) (pow Y 2) = pow Z 3) ∧
    (∀ d, Divides d X → Divides d Y → IsUnit d) ∧
    (∀ d, Divides d X → Divides d Z → IsUnit d) ∧
    (∀ d, Divides d Y → Divides d Z → IsUnit d) ∧
    1 < norm X ∧ 1 < norm Y ∧ 1 < norm Z ∧
    (7*2 + 7*3 + 2*3 : Nat) < 7*2*3 ∧ (∀ b ∈ known, ¬intrinsicSameClass candidate b) :=
  ⟨identity,coprime_only_unit_divisors coprimeXY,coprime_only_unit_divisors coprimeXZ,
    coprime_only_unit_divisors coprimeYZ,by decide,by decide,by decide,by decide,
    outside_intrinsic⟩

#print axioms intrinsic_construction
end PeggCandidate
