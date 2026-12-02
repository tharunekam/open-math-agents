module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public section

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
  cases u <;> cases c <;> simp [orient,rotate,norm,Int.add_comm]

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

#print axioms pegg_construction
end PeggCandidate

namespace PeggCandidate.Standard

/-- Convert integer coordinates to mathlib's Gaussian integer ring. -/
def toG (z : Gaussian) : GaussianInt := ⟨z.re,z.im⟩

theorem map_one : toG one = 1 := by ext <;> simp [toG,one]
theorem map_add (z w : Gaussian) : toG (add z w) = toG z + toG w := by ext <;> simp [toG,add]
theorem map_neg (z : Gaussian) : toG (neg z) = -(toG z) := by ext <;> simp [toG,neg]

theorem map_mul (z w : Gaussian) : toG (mul z w) = toG z * toG w := by
  ext <;> simp [toG,mul]
  ring

theorem map_pow (z : Gaussian) (n : Nat) : toG (pow z n) = (toG z)^n := by
  induction n with
  | zero => exact map_one.trans (pow_zero _).symm
  | succ n h => simp only [pow, map_mul, h, pow_succ]

theorem norm_toG (z : Gaussian) : (toG z).norm = norm z := by
  simp [toG,Zsqrtd.norm,norm]

theorem coprime_toG {z w : Gaussian} (h : Coprime z w) : IsCoprime (toG z) (toG w) := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨toG a,toG b,?_⟩
  simpa only [map_add,map_mul,map_one] using congrArg toG hab

def signed (d : Display) : List GaussianInt :=
  [(toG d.x)^d.p,(toG d.y)^d.q,-((toG d.z)^d.r)]

theorem signed_eq (d : Display) : signed d = (signedTerms d).map toG := by
  simp [signed,signedTerms,map_pow,map_neg]

def orientG (u : GaussianIntˣ) (conjugate : Bool) (z : GaussianInt) : GaussianInt :=
  (u : GaussianInt) * (if conjugate then star z else z)

theorem norm_orientG (u : GaussianIntˣ) (c : Bool) (z : GaussianInt) :
    (orientG u c z).norm = z.norm := by
  have hu : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : Int) ≤ 0) _).mpr u.isUnit
  cases c <;> simp [orientG,Zsqrtd.norm_mul,hu,Zsqrtd.norm_conj]

/-- Equivalence of signed powered terms under an arbitrary unit of mathlib's ring,
optional simultaneous conjugation, and an arbitrary permutation. -/
def sameClass (d e : Display) : Prop :=
  ∃ u c, ((signed d).map (orientG u c)).Perm (signed e)

theorem excluded (d : Display) (hd : d ∈ known) : ¬sameClass candidate d := by
  intro he
  obtain ⟨u,c,hp⟩ := he
  have hfirst : (toG X)^7 ∈ signed candidate := by simp [signed,candidate]
  have ht : orientG u c ((toG X)^7) ∈ signed d :=
    hp.mem_iff.mp (List.mem_map.mpr ⟨_,hfirst,rfl⟩)
  rw [signed_eq] at ht
  obtain ⟨t,ht,hmap⟩ := List.mem_map.mp ht
  have hlt : norm t < threshold :=
    of_decide_eq_true ((List.all_eq_true.mp old_small) t (List.mem_flatMap.mpr ⟨d,hd,ht⟩))
  have hbound : (orientG u c ((toG X)^7)).norm < threshold := by
    rw [←hmap,norm_toG]
    exact hlt
  rw [norm_orientG,←map_pow,norm_toG] at hbound
  exact (Int.not_lt_of_ge candidate_large) hbound

theorem full_construction :
    (toG X)^7 + (toG Y)^2 = (toG Z)^3 ∧
    IsCoprime (toG X) (toG Y) ∧ IsCoprime (toG X) (toG Z) ∧ IsCoprime (toG Y) (toG Z) ∧
    1 < (toG X).norm ∧ 1 < (toG Y).norm ∧ 1 < (toG Z).norm ∧
    (1/7 + 1/2 + 1/3 : ℚ) < 1 ∧ (∀ d ∈ known, ¬sameClass candidate d) := by
  refine ⟨?_,coprime_toG coprimeXY,coprime_toG coprimeXZ,coprime_toG coprimeYZ,?_,?_,?_,?_,excluded⟩
  · simpa only [map_add,map_pow] using congrArg toG identity
  · rw [norm_toG]; decide
  · rw [norm_toG]; decide
  · rw [norm_toG]; decide
  · norm_num

#print axioms full_construction
end PeggCandidate.Standard
