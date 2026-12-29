import SelmerRank.ShortFiveDivisionPolynomials

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)

omit [CharZero F] in
theorem shortPsi5Poly_derivative_eval (x : F) :
    (shortPsi5Poly W).derivative.eval x=
      20*shortRhs W x*(4*shortTangentNumerator W x*shortPsi4Factor W x-(shortPsi3 W x)^2) := by
  simp [shortPsi5Poly,shortRhsPoly,shortPsi4FactorPoly,shortPsi3Poly,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow,
    shortRhs,shortPsi4Factor,shortPsi3,shortTangentNumerator]
  ring

theorem shortPsi5Poly_roots_card [IsAlgClosed F] [W.IsShortNF] [W.IsElliptic] :
    (shortPsi5Poly W).roots.toFinset.card=12 := by
  have hP : shortPsi5Poly W≠0 := ne_zero_of_natDegree_gt (n:=0) (by rw [shortPsi5Poly_degree]; decide)
  rw [polynomial_distinct_roots_card _ hP,shortPsi5Poly_degree]
  intro x hx
  rw [shortPsi5Poly_eval] at hx
  obtain ⟨hg,hp,ht⟩ := shortPsi5_root_factors_nonzero W x hx
  rw [shortPsi5Poly_derivative_eval]
  apply mul_ne_zero (mul_ne_zero (by norm_num) hg)
  intro he
  have hq : 32*(shortRhs W x)^2*shortPsi4Factor W x=(shortPsi3 W x)^3 :=
    sub_eq_zero.mp hx
  have ht' : shortTangentNumerator W x*shortPsi3 W x=8*(shortRhs W x)^2 := by
    have hh : (shortPsi3 W x)^2*
        (shortTangentNumerator W x*shortPsi3 W x-8*(shortRhs W x)^2)=0 := by
      linear_combination (shortTangentNumerator W x)*(-hq)+8*(shortRhs W x)^2*he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hp))
  apply ht
  rw [shortPsi4Factor,ht',sub_self]

end SelmerRank
