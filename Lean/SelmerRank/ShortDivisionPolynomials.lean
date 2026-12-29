import SelmerRank.GeometricDoubling
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.ComputeDegree

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)

def shortRhs (x : F) : F := x^3+W.a₄*x+W.a₆
def shortTangentNumerator (x : F) : F := 3*x^2+W.a₄
def shortPsi3 (x : F) : F := 12*x*shortRhs W x-(shortTangentNumerator W x)^2
def shortPsi4Factor (x : F) : F := shortTangentNumerator W x*shortPsi3 W x-8*(shortRhs W x)^2
def shortPhi3 (x : F) : F := x*(shortPsi3 W x)^2-8*shortRhs W x*shortPsi4Factor W x

def shortRhsPoly : F[X] := X^3+C W.a₄*X+C W.a₆
def shortPsi3Poly : F[X] := 3*X^4+C (6*W.a₄)*X^2+C (12*W.a₆)*X-C (W.a₄^2)
def shortPsi4FactorPoly : F[X] :=
  X^6+C (5*W.a₄)*X^4+C (20*W.a₆)*X^3-C (5*W.a₄^2)*X^2-
  C (4*W.a₄*W.a₆)*X-C (8*W.a₆^2+W.a₄^3)
def shortPhi3Poly : F[X] := X*(shortPsi3Poly W)^2-8*shortRhsPoly W*shortPsi4FactorPoly W

omit [CharZero F] in
theorem shortRhsPoly_eval (x : F) : (shortRhsPoly W).eval x=shortRhs W x := by
  simp [shortRhsPoly,shortRhs]

omit [CharZero F] in
theorem shortPsi3Poly_eval (x : F) : (shortPsi3Poly W).eval x=shortPsi3 W x := by
  simp [shortPsi3Poly,shortPsi3,shortRhs,shortTangentNumerator]
  ring

omit [CharZero F] in
theorem shortPsi4FactorPoly_eval (x : F) : (shortPsi4FactorPoly W).eval x=shortPsi4Factor W x := by
  simp [shortPsi4FactorPoly,shortPsi4Factor,shortPsi3,shortRhs,shortTangentNumerator]
  ring

omit [CharZero F] in
theorem shortPhi3Poly_eval (x : F) : (shortPhi3Poly W).eval x=shortPhi3 W x := by
  simp [shortPhi3Poly,shortPhi3,shortPsi3Poly_eval,shortRhsPoly_eval,shortPsi4FactorPoly_eval]

theorem shortPsi3Poly_degree : (shortPsi3Poly W).natDegree=4 := by
  unfold shortPsi3Poly
  compute_degree!

omit [CharZero F] in
theorem shortPsi3Poly_derivative : (shortPsi3Poly W).derivative=12*shortRhsPoly W := by
  simp [shortPsi3Poly,shortRhsPoly,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow]
  simp only [Polynomial.C_ofNat]
  ring

variable [W.IsShortNF] [W.IsElliptic]

omit [CharZero F] in
theorem shortRhs_tangent_no_common (x : F) (h : shortRhs W x=0) :
    shortTangentNumerator W x≠0 := by
  intro hD
  have hA : W.a₄= -3*x^2 := by unfold shortTangentNumerator at hD; linear_combination hD
  have hB : W.a₆=2*x^3 := by unfold shortRhs at h; rw [hA] at h; linear_combination h
  apply W.Δ'.ne_zero
  rw [coe_Δ',Δ_of_isShortNF,hA,hB]
  ring

omit [CharZero F] in
theorem shortPsi3_ne_zero_of_rhs_zero (x : F) (h : shortRhs W x=0) :
    shortPsi3 W x≠0 := by
  unfold shortPsi3
  rw [h,mul_zero,zero_sub,neg_ne_zero]
  exact pow_ne_zero _ (shortRhs_tangent_no_common W x h)

omit [CharZero F] in
theorem shortPsi3_zero_rhs_ne_zero (x : F) (h : shortPsi3 W x=0) :
    shortRhs W x≠0 := fun hg=>shortPsi3_ne_zero_of_rhs_zero W x hg h

theorem shortPhi3_ne_zero_of_psi_zero (x : F) (h : shortPsi3 W x=0) :
    shortPhi3 W x≠0 := by
  have hg := shortPsi3_zero_rhs_ne_zero W x h
  unfold shortPhi3 shortPsi4Factor
  rw [h]
  simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_sub,sub_neg_eq_add,zero_add,mul_neg]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hg) (mul_ne_zero (by norm_num) (pow_ne_zero _ hg))

end SelmerRank
