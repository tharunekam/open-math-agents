import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# A dimension-two certificate for the first inequality in MathOverflow 224121

For exponent `k = 2`, the determinant gap is a cubic polynomial in `s^4` after
writing the second matrix as `s` times a rank-one perturbation of the identity.
The three coefficients in the remaining parameters are integer polynomials.
`c1_good`, `c2_good` and `c3_good` check the signs of every coefficient by kernel
reduction. The evaluation lemmas transfer those checks to real parameters.
The public theorem `MO224121.det_first_k_two` states the normalized real case.
-/
namespace MO224121.Scale

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def mixed (A B : M2) : ℝ :=
  A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1

theorem det_linear (A B : M2) (u : ℝ) :
    (A + u • B).det = A.det + u * mixed A B + u ^ 2 * B.det := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mixed]
  ring

theorem det_quadratic (A B C : M2) (u : ℝ) :
    (A + u • B + u ^ 2 • C).det =
      A.det + u * mixed A B + u ^ 2 * (B.det + mixed A C) +
        u ^ 3 * mixed B C + u ^ 4 * C.det := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mixed]
  ring

theorem gap_decomposition (P Q Z : M2) (u : ℝ) :
    (P ^ 2 + u • Z + u ^ 2 • (Q ^ 2)).det - (P + u • Q).det ^ 2 =
      u * (mixed (P ^ 2) Z - 2 * P.det * mixed P Q) +
      u ^ 2 * (Z.det + mixed (P ^ 2) (Q ^ 2) - mixed P Q ^ 2 - 2 * P.det * Q.det) +
      u ^ 3 * (mixed Z (Q ^ 2) - 2 * Q.det * mixed P Q) := by
  rw [det_quadratic, det_linear, Matrix.det_pow, Matrix.det_pow]
  ring


end MO224121.Scale

namespace MO224121
noncomputable section

private structure Arithmetic (R : Type) where
  z : R
  o : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  good : R → Bool
  iz : R → Bool

private structure Interpretation {R : Type} (K : Arithmetic R) where
  val : R → ℝ
  hz : val K.z = 0
  ho : val K.o = 1
  ha (a b) : val (K.add a b) = val a + val b
  hm (a b) : val (K.mul a b) = val a * val b
  hn (a) : val (K.neg a) = -val a
  hg (a) : K.good a = true → 0 ≤ val a
  hi (a) : K.iz a = true → val a = 0

/-- Coefficient lists are ordered from constant term to highest degree. -/
private def addP {R} (K : Arithmetic R) : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => K.add a b :: addP K p q

/-- Multiplication by the polynomial variable, preserving an empty zero polynomial. -/
private def shiftP {R} (K : Arithmetic R) : List R → List R
  | [] => []
  | a :: p => K.z :: a :: p

private def mulP {R} (K : Arithmetic R) : List R → List R → List R
  | [], _ => []
  | a :: p, q => addP K (if K.iz a then [] else q.map (K.mul a)) (shiftP K (mulP K p q))

private def pol {R} (K : Arithmetic R) : Arithmetic (List R) :=
  ⟨[], [K.o], addP K, mulP K, List.map K.neg, fun p => p.all K.good, List.isEmpty⟩

private def ev {R} (f : R → ℝ) (x : ℝ) : List R → ℝ
  | [] => 0
  | a :: p => f a + x * ev f x p

private theorem ev_add {R} {K : Arithmetic R} (M : Interpretation K) (x : ℝ)
    (p q : List R) : ev M.val x (addP K p q) = ev M.val x p + ev M.val x q := by
  induction p generalizing q with
  | nil => simp [addP, ev]
  | cons a p ih => cases q with
    | nil => simp [addP, ev]
    | cons b q => simp only [addP, ev, M.ha, ih]; ring

private theorem ev_scale {R} {K : Arithmetic R} (M : Interpretation K) (x : ℝ)
    (a : R) (q : List R) : ev M.val x (q.map (K.mul a)) = M.val a * ev M.val x q := by
  induction q with
  | nil => simp [ev]
  | cons b q ih => simp only [List.map_cons, ev, M.hm, ih]; ring

private theorem ev_shift {R} {K : Arithmetic R} (M : Interpretation K) (x : ℝ)
    (p : List R) : ev M.val x (shiftP K p) = x * ev M.val x p := by
  cases p <;> simp [shiftP, ev, M.hz]

private theorem ev_mul {R} {K : Arithmetic R} (M : Interpretation K) (x : ℝ)
    (p q : List R) : ev M.val x (mulP K p q) = ev M.val x p * ev M.val x q := by
  induction p with
  | nil => simp [ev, mulP]
  | cons a p ih =>
    cases h : K.iz a with
    | false => simp only [mulP, h, Bool.false_eq_true, ↓reduceIte, ev_add M, ev_scale M, ev_shift M, ev, ih]; ring
    | true => simp only [mulP, h, ↓reduceIte, ev_add M, ev_shift M, ev, M.hi a h, ih]; ring

private theorem ev_neg {R} {K : Arithmetic R} (M : Interpretation K) (x : ℝ)
    (p : List R) : ev M.val x (p.map K.neg) = -ev M.val x p := by
  induction p with
  | nil => simp [ev]
  | cons a p ih => simp only [List.map_cons, ev, M.hn, ih]; ring

private theorem ev_good {R} {K : Arithmetic R} (M : Interpretation K) (x : ℝ) (hx : 0 ≤ x)
    (p : List R) (h : p.all K.good = true) : 0 ≤ ev M.val x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true_iff] at h
    exact add_nonneg (M.hg a h.1) (mul_nonneg hx (ih h.2))

private def interpPol {R} {K : Arithmetic R} (M : Interpretation K) (x : ℝ) (hx : 0 ≤ x) :
    Interpretation (pol K) where
  val := ev M.val x
  hz := rfl
  ho := by simp [pol, ev, M.ho]
  ha := ev_add M x
  hm := ev_mul M x
  hn := ev_neg M x
  hg := ev_good M x hx
  hi := by intro a h; cases a <;> simp_all [ev, pol]

private def ints : Arithmetic Int := ⟨0, 1, (· + ·), (· * ·), Neg.neg, fun i => decide (0 ≤ i), fun i => decide (i = 0)⟩
private def intModel : Interpretation ints where
  val := (Int.cast : ℤ → ℝ)
  hz := Int.cast_zero
  ho := Int.cast_one
  ha := Int.cast_add
  hm := Int.cast_mul
  hn := Int.cast_neg
  hg := by intro a h; change decide (0 ≤ a) = true at h; exact_mod_cast (of_decide_eq_true h)

  hi := by intro a h; change decide (a = 0) = true at h; simp [of_decide_eq_true h]

private structure Four (R : Type) where
  a : R
  b : R
  c : R
  d : R

private def Four.add {R} (K : Arithmetic R) (U V : Four R) : Four R :=
  ⟨K.add U.a V.a, K.add U.b V.b, K.add U.c V.c, K.add U.d V.d⟩
private def Four.mul {R} (K : Arithmetic R) (U V : Four R) : Four R :=
  ⟨K.add (K.mul U.a V.a) (K.mul U.b V.c), K.add (K.mul U.a V.b) (K.mul U.b V.d),
   K.add (K.mul U.c V.a) (K.mul U.d V.c), K.add (K.mul U.c V.b) (K.mul U.d V.d)⟩
private def Four.det {R} (K : Arithmetic R) (U : Four R) : R :=
  K.add (K.mul U.a U.d) (K.neg (K.mul U.b U.c))

private abbrev Matrix₂ := Matrix (Fin 2) (Fin 2) ℝ
private def mat {R} {K : Arithmetic R} (M : Interpretation K) (U : Four R) : Matrix₂ :=
  !![M.val U.a, M.val U.b; M.val U.c, M.val U.d]
private theorem mat_add {R} {K : Arithmetic R} (M : Interpretation K) (U V : Four R) :
    mat M (U.add K V) = mat M U + mat M V := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Four.add, M.ha]
private theorem mat_mul {R} {K : Arithmetic R} (M : Interpretation K) (U V : Four R) :
    mat M (U.mul K V) = mat M U * mat M V := by simp only [mat, Four.mul, Matrix.mul_fin_two, M.ha, M.hm]
private theorem mat_det {R} {K : Arithmetic R} (M : Interpretation K) (U : Four R) :
    M.val (U.det K) = (mat M U).det := by simp only [mat, Four.det, M.ha, M.hm, M.hn, Matrix.det_fin_two_of, sub_eq_add_neg]


private def disc {R} (K : Arithmetic R) (p q : Four R) :=
  K.add (K.add (K.mul p.a q.d) (K.mul p.d q.a)) (K.neg (K.add (K.mul p.b q.c) (K.mul p.c q.b)))
/-- The three nonconstant coefficients of the gap in the scale parameter `s^4`. -/
private def coefficients {R} (K : Arithmetic R) (A B : Four R) : R × R × R :=
  let A2 := A.mul K A
  let B2 := B.mul K B
  let P := A2.mul K A2
  let Q := B2.mul K B2
  let C := ((A.mul K B).mul K B).mul K A
  let D := ((B.mul K A).mul K A).mul K B
  let Z := (C.mul K C).add K (D.mul K D)
  let h := disc K P Q
  let p := P.det K
  let q := Q.det K
  let dbl (a : R) := K.add a a
  let P2 := P.mul K P
  let Q2 := Q.mul K Q
  ⟨K.add (disc K P2 Z) (K.neg (dbl (K.mul p h))),
   K.add (K.add (Z.det K) (disc K P2 Q2)) (K.neg (K.add (K.mul h h) (dbl (K.mul p q)))),
   K.add (disc K Z Q2) (K.neg (dbl (K.mul q h)))⟩

/-- A polynomial in three variables, with the outer list indexed by the exponent of `t`. -/
private abbrev Poly := List (List (List ℤ))
private abbrev K := pol (pol (pol ints))
private def coordX : Poly := [[[0,1]]]
private def coordY : Poly := [[[], [1]]]
private def coordT : Poly := [[], [[1]]]
private def polyA : Four Poly := ⟨K.add K.o coordX, K.z, K.z, K.o⟩
private def polyB : Four Poly :=
  let yt := K.mul coordY coordT
  ⟨K.add K.o coordY, yt, yt, K.add K.o (K.mul yt coordT)⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem c1_good : K.good (coefficients K polyA polyB).1 = true := by decide +kernel
#print axioms c1_good
private theorem c2_good : K.good (coefficients K polyA polyB).2.1 = true := by decide +kernel
#print axioms c2_good
private theorem c3_good : K.good (coefficients K polyA polyB).2.2 = true := by decide +kernel
#print axioms c3_good

private theorem val_disc {R} {K : Arithmetic R} (M : Interpretation K) (P Q : Four R) :
    M.val (disc K P Q) = Scale.mixed (mat M P) (mat M Q) := by
  simp only [mat, disc, M.ha, M.hn, M.hm, Scale.mixed, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Diagonalized first input with smaller eigenvalue one. -/
def normalA (x : ℝ) : Matrix₂ := !![1+x,0;0,1]
/-- Second input before scaling, with eigenvector proportional to `(1,t)`. -/
def baseB (y t : ℝ) : Matrix₂ := !![1+y,y*t;y*t,1+y*t^2]

/-- The first conjectured inequality at `n=k=2` for the real normal form. -/
theorem det_first_k_two (x y t s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hs : 0 < s) :
    let A := normalA x
    let B := s • baseB y t
    (A ^ 4 + B ^ 4).det ^ 2 ≤ (A ^ 8 + (A*B*B*A) ^ 2 + (B*A*A*B) ^ 2 + B ^ 8).det := by
  dsimp only
  let M := interpPol (interpPol (interpPol intModel x hx) y hy) t ht
  have ha : mat M polyA = normalA x := by
    simp only [mat,polyA,M.ha,M.ho,M.hz]
    simp [M,coordX,interpPol,pol,ev,ints,intModel,normalA]
  have hb : mat M polyB = baseB y t := by
    simp only [mat,polyB,M.hm,M.ha,M.ho]
    simp [M,coordT,coordY,interpPol,pol,ev,ints,intModel,baseB,pow_two,mul_assoc]
  let A := normalA x
  let B := baseB y t
  let P := A^4
  let Q := B^4
  let C := A*B*B*A
  let D := B*A*A*B
  let Z := C^2+D^2
  have fourth (X : Matrix₂) : (X*X)*(X*X)=X^4 := by simpa only [sq] using (pow_add X 2 2).symm
  have c1 := M.hg _ c1_good
  have c2 := M.hg _ c2_good
  have c3 := M.hg _ c3_good
  simp only [coefficients, M.ha, M.hn, M.hm, val_disc, mat_det, mat_add, mat_mul, ha, hb, fourth] at c1 c2 c3
  have g1 : 0 ≤ Scale.mixed (P^2) Z - 2*P.det*Scale.mixed P Q := by
    convert c1 using 1
    simp only [P,Q,Z,C,D,A,B,sq]
    ring
  have g2 : 0 ≤ Z.det + Scale.mixed (P^2) (Q^2) - (Scale.mixed P Q)^2 - 2*P.det*Q.det := by
    convert c2 using 1
    simp only [P,Q,Z,C,D,A,B,sq]
    ring
  have g3 : 0 ≤ Scale.mixed Z (Q^2) - 2*Q.det*Scale.mixed P Q := by
    convert c3 using 1
    simp only [P,Q,Z,C,D,A,B,sq]
    ring
  let u := s^4
  have hu : 0 ≤ u := pow_nonneg hs.le _
  have hgap : 0 ≤ (P^2 + u • Z + u^2 • (Q^2)).det - (P + u • Q).det^2 := by
    rw [Scale.gap_decomposition]
    exact add_nonneg (add_nonneg (mul_nonneg hu g1) (mul_nonneg (pow_nonneg hu _) g2)) (mul_nonneg (pow_nonneg hu _) g3)
  have eighth (X : Matrix₂) : (X^4)^2 = X^8 := (pow_mul X 4 2).symm
  have s8 : (s^4)^2 = s^8 := (pow_mul s 4 2).symm
  have sc : (s*s)^2 = s^4 := by ring
  apply sub_nonneg.mp
  simpa only [P,Q,Z,C,D,A,B,u,eighth,s8,smul_add,smul_pow,Matrix.mul_smul,Matrix.smul_mul,smul_smul,sc,add_assoc] using hgap

#print axioms det_first_k_two
end
end MO224121
