import SelmerRank.HomogeneousLineDegree
import SelmerRank.PolynomialSylvesterNonzero
import SelmerRank.MvPolynomialFiniteZeroCount

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical BigOperators

namespace SelmerRank

/-- Integral homogeneous discriminant polynomial with a verified transverse
line of full degree and nonzero discriminant. The direction has first
coordinate one for a unimodular shear of the coefficient lattice. -/
structure HomogeneousDiscriminant (n e : ℕ) where
  polynomial : MvPolynomial (Fin (n+1)) ℤ
  homogeneous : polynomial.IsHomogeneous e
  direction : Fin (n+1)→ℤ
  direction_zero : direction 0=1
  leading_ne_zero : MvPolynomial.eval direction polynomial≠0
  base : Fin n→ℤ
  resultant_ne_zero : let P := mvPolynomialAffineLine direction (Fin.cons 0 base) polynomial
    (polynomialSylvester e (e-1) P P.derivative).det≠0

namespace HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)

def poly (R : Type) [CommRing R] : MvPolynomial (Fin (n+1)) R :=
  MvPolynomial.map (Int.castRingHom R) D.polynomial

def directionAt (R : Type) [CommRing R] : Fin (n+1)→R := fun i=>D.direction i

def leading : ℤ := MvPolynomial.eval D.direction D.polynomial

def line {R : Type} [CommRing R] (x : Fin (n+1)→R) : R[X] :=
  mvPolynomialAffineLine (D.directionAt R) x (D.poly R)

def resultantPolynomial : MvPolynomial (Fin n) ℤ :=
  let P := D.line (Fin.cons 0 MvPolynomial.X)
  (polynomialSylvester e (e-1) P P.derivative).det

def resultant : ℤ :=
  let P := mvPolynomialAffineLine D.direction (Fin.cons 0 D.base) D.polynomial
  (polynomialSylvester e (e-1) P P.derivative).det

theorem leading_ne_zero' : D.leading≠0 := D.leading_ne_zero

theorem resultant_ne_zero' : D.resultant≠0 := D.resultant_ne_zero

variable {R S : Type} [CommRing R] [CommRing S]

theorem poly_map (φ : R→+*S) : MvPolynomial.map φ (D.poly R)=D.poly S := by
  unfold poly
  rw [MvPolynomial.map_map]
  rw [show φ.comp (Int.castRingHom R)=Int.castRingHom S from Subsingleton.elim _ _]

theorem directionAt_zero : D.directionAt R 0=1 := by simp [directionAt,D.direction_zero]

theorem directionAt_map (φ : R→+*S) (i : Fin (n+1)) :
    φ (D.directionAt R i)=D.directionAt S i := by simp [directionAt]

theorem eval_map (φ : R→+*S) (x : Fin (n+1)→R) :
    φ (MvPolynomial.eval x (D.poly R))=MvPolynomial.eval (fun i=>φ (x i)) (D.poly S) := by
  rw [← D.poly_map φ,← MvPolynomial.eval₂_eq_eval_map]
  change φ (MvPolynomial.eval₂ (RingHom.id R) x (D.poly R))=_
  rw [MvPolynomial.hom_eval₂,RingHom.comp_id]

theorem line_map (φ : R→+*S) (x : Fin (n+1)→R) :
    (D.line x).map φ=D.line (fun i=>φ (x i)) := by
  unfold line mvPolynomialAffineLine
  rw [← D.poly_map φ]
  induction D.poly R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,Polynomial.map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,hp]
    congr 1
    simp only [MvPolynomial.eval₂Hom_X',MvPolynomial.map_X,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X,D.directionAt_map]
    simp [directionAt]

theorem line_eval (x : Fin (n+1)→R) (t : R) :
    (D.line x).eval t=MvPolynomial.eval (fun i=>D.directionAt R i*t+x i) (D.poly R) :=
  mvPolynomialAffineLine_eval _ _ _ _

theorem poly_homogeneous : (D.poly R).IsHomogeneous e := D.homogeneous.map _

theorem leading_eq_eval : MvPolynomial.eval (D.directionAt R) (D.poly R)=(D.leading:R) := by
  unfold poly leading directionAt
  rw [MvPolynomial.eval_map]
  change _=Int.castRingHom R (MvPolynomial.eval D.direction D.polynomial)
  rw [← MvPolynomial.eval₂_id,MvPolynomial.hom_eval₂,RingHom.comp_id]
  rfl

theorem line_top (x : Fin (n+1)→R) :
    PolynomialDegreeTop e (D.line x) (D.leading:R) := by
  rw [← D.leading_eq_eval (R:=R)]
  exact mvPolynomialAffineLine_top D.poly_homogeneous _ _

theorem resultantPolynomial_eval (y : Fin n→R) :
    MvPolynomial.eval y (D.resultantPolynomial.map (Int.castRingHom R))=
      let P := D.line (Fin.cons 0 y)
      (polynomialSylvester e (e-1) P P.derivative).det := by
  unfold resultantPolynomial
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) y
  rw [MvPolynomial.eval_map]
  change φ _=_
  rw [φ.map_det]
  change ((polynomialSylvester e (e-1) (D.line (Fin.cons 0 MvPolynomial.X))
    (D.line (Fin.cons 0 MvPolynomial.X)).derivative).map φ).det=_
  rw [polynomialSylvester_map,← Polynomial.derivative_map,D.line_map]
  have he : (fun i=>φ (Fin.cons (α:=fun _=>MvPolynomial (Fin n) ℤ) 0 MvPolynomial.X i))=Fin.cons 0 y := by
    funext i
    cases i using Fin.cases with
    | zero => exact map_zero φ
    | succ i => exact MvPolynomial.eval₂Hom_X' _ _ _
  rw [he]

theorem resultantPolynomial_witness :
    MvPolynomial.eval D.base D.resultantPolynomial=D.resultant := by
  have he : D.resultantPolynomial.map (Int.castRingHom ℤ)=D.resultantPolynomial := by
    rw [show Int.castRingHom ℤ=RingHom.id ℤ from Subsingleton.elim _ _,MvPolynomial.map_id]
  rw [← he,D.resultantPolynomial_eval]
  unfold resultant line poly directionAt
  rw [show Int.castRingHom ℤ=RingHom.id ℤ from Subsingleton.elim _ _,MvPolynomial.map_id]
  rfl

theorem resultantPolynomial_map_ne_zero {F : Type} [Field F] (h : (D.resultant:F)≠0) :
    D.resultantPolynomial.map (Int.castRingHom F)≠0 := by
  intro hz
  have he := congrArg (MvPolynomial.eval (fun i=>(D.base i:F))) hz
  rw [MvPolynomial.eval_map,map_zero] at he
  have hw := congrArg (Int.castRingHom F) D.resultantPolynomial_witness
  rw [← MvPolynomial.eval₂_id,MvPolynomial.hom_eval₂,RingHom.comp_id] at hw
  exact h (hw.symm.trans he)

end HomogeneousDiscriminant
end SelmerRank
