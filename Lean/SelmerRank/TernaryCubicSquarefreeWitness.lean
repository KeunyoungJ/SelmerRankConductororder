import SelmerRank.TernaryCubicDiscriminantDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Polynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank

def ternaryCubicDirection : Fin 10→ℤ := ![1,0,0,0,0,0,1,0,0,1]
def ternaryCubicTransverseBase : Fin 9→ℤ := ![1,1,0,0,0,0,1,0,0]

def ternaryCubicWitnessPolynomial : ℤ[X] :=
  (272097792)*X^12+
  (241864704)*X^9+
  (-80621568)*X^8+
  (53747712)*X^7+
  (35831808)*X^6+
  (-11943936)*X^5+
  (13934592)*X^4+
  (884736)*X^3+
  (884736)*X^1

def ternaryCubicWitnessU : ℤ[X] :=
  (44)*X^10+
  (42)*X^9+
  (4)*X^8+
  (24)*X^7+
  (18)*X^6+
  (27)*X^5+
  (3)*X^4+
  (4)*X^3+
  (46)*X^2+
  (28)*X^1+
  (-7)*X^0

def ternaryCubicWitnessV : ℤ[X] :=
  (30)*X^11+
  (47)*X^10+
  (-34)*X^9+
  (-29)*X^8+
  (49)*X^7+
  (22)*X^6+
  (21)*X^5+
  (40)*X^4+
  (31)*X^3+
  (10)*X^2+
  (7)*X^1+
  (21)*X^0

def ternaryCubicWitnessW : ℤ[X] :=
  (1088391168)*X^22+
  (1632586752)*X^21+
  (-1088391168)*X^20+
  (-120932352)*X^19+
  (2519424000)*X^18+
  (-137728512)*X^17+
  (610260480)*X^16+
  (2536593408)*X^15+
  (1161298944)*X^14+
  (887887872)*X^13+
  (1147322880)*X^12+
  (1290774528)*X^11+
  (258342912)*X^10+
  (278691840)*X^9+
  (536592384)*X^8+
  (-80510976)*X^7+
  (106389504)*X^6+
  (52199424)*X^5+
  (-8626176)*X^4+
  (12386304)*X^3+
  (884736)*X^2+
  (183955)*X^0

theorem ternaryCubicWitness_bezout :
    ternaryCubicWitnessU*ternaryCubicWitnessPolynomial+
      ternaryCubicWitnessV*ternaryCubicWitnessPolynomial.derivative=1+101*ternaryCubicWitnessW := by
  unfold ternaryCubicWitnessU ternaryCubicWitnessV ternaryCubicWitnessPolynomial ternaryCubicWitnessW
  simp [Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_pow]
  ring

theorem ternaryCubicDirection_discriminant :
    ternaryCubicDiscriminant ternaryCubicDirection=272097792 := by
  have hm : ternaryCubicDiscriminantMatrix ternaryCubicDirection=
      (!![3,0,0,0,0,0;0,0,0,3,0,0;0,0,0,0,0,3;0,0,0,0,216,0;0,0,216,0,0,0;0,216,0,0,0,0]:Matrix (Fin 6) (Fin 6) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,
      ternaryCubicHessianCoeffs,ternaryCubicDirection]
  rw [ternaryCubicDiscriminant,hm]
  norm_num [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Matrix.det_fin_three,
    Fin.succAbove]

theorem ternaryCubicWitness_line :
    mvPolynomialAffineLine ternaryCubicDirection (Fin.cons 0 ternaryCubicTransverseBase)
      ternaryCubicDiscriminantPolynomial=ternaryCubicWitnessPolynomial := by
  let a : Fin 10→ℤ[X] := fun i=>C (ternaryCubicDirection i)*X+C (Fin.cons (α:=fun _=>ℤ) 0 ternaryCubicTransverseBase i)
  have ha : mvPolynomialAffineLine ternaryCubicDirection (Fin.cons 0 ternaryCubicTransverseBase)
      ternaryCubicDiscriminantPolynomial=ternaryCubicDiscriminant a := by
    rw [ternaryCubicDiscriminantPolynomial,ternaryCubicDiscriminant_map]
    congr 1
    funext i
    simp [a,mvPolynomialAffineLine]
  rw [ha,ternaryCubicDiscriminant]
  have hm : ternaryCubicDiscriminantMatrix a=
      !![3*X,2,2,0,0,0;
         1,0,0,3*X,2,0;
         1,0,0,1,0,3*X;
         0,32-48*X,-48*X-16,-24*X,216*X^3,72*X^2;
         16-24*X,-48*X,216*X^3,-24,144*X^2-16,72*X^2+24*X;
         -24*X-8,216*X^3,144*X^2,72*X^2-8,144*X^2+48*X,72*X] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [a,ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,
      ternaryCubicHessianCoeffs,ternaryCubicDirection,ternaryCubicTransverseBase] <;> ring
  rw [hm]
  simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove,
    ternaryCubicWitnessPolynomial]
  ring

end SelmerRank
