import SelmerRank.QuarticSingularMass
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def quarticDiscLine (b c d r : R) : R[X] :=
  (BinaryQuartic.mk X (C b) (C c) (C d) (X+C r)).discInvariant

theorem quarticDiscLine_eval (b c d r t : R) :
    (quarticDiscLine b c d r).eval t = (BinaryQuartic.mk t b c d (t+r)).discInvariant := by
  change (evalRingHom t) (quarticDiscLine b c d r) = _
  rw [quarticDiscLine,← BinaryQuartic.map_discInvariant (φ:=evalRingHom t)]
  simp [BinaryQuartic.map]

theorem quarticDiscLine_expansion (b c d r : R) :
    quarticDiscLine b c d r =
      C 4*(C 12*X^2+C (12*r)*X+C (-3*b*d+c^2))^3 -
      (C (72*c)*X^2+C (72*c*r-27*d^2-27*b^2)*X+
        C (9*b*c*d-27*b^2*r-2*c^3))^2 := by
  simp only [quarticDiscLine,BinaryQuartic.discInvariant,BinaryQuartic.I,BinaryQuartic.J,
    map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
  ring

variable {F : Type} [Field F] [CharZero F]

/-- Moving in the fixed quartic direction x⁴+y⁴ gives a degree-six
discriminant polynomial with constant leading coefficient. -/
theorem quarticDiscLine_degree_leading (b c d r : F) :
    (quarticDiscLine b c d r).natDegree = 6 ∧
      (quarticDiscLine b c d r).leadingCoeff = 6912 := by
  let P : F[X] := C 12*X^2+C (12*r)*X+C (-3*b*d+c^2)
  let Q : F[X] := C (72*c)*X^2+C (72*c*r-27*d^2-27*b^2)*X+
    C (9*b*c*d-27*b^2*r-2*c^3)
  have hP : P.natDegree=2 := natDegree_quadratic (by norm_num : (12:F) ≠ 0)
  have hPl : P.leadingCoeff=12 := leadingCoeff_quadratic (by norm_num : (12:F) ≠ 0)
  have hQ : Q.natDegree≤2 := natDegree_quadratic_le
  have hP₃ : (C (4:F)*P^3).natDegree=6 := by
    rw [natDegree_C_mul (by norm_num : (4:F) ≠ 0),natDegree_pow,hP]
  have hQ₂ : (Q^2).natDegree ≤ 4 := natDegree_pow_le_of_le 2 hQ
  have hlt : (Q^2).natDegree < (C (4:F)*P^3).natDegree := by omega
  have he := quarticDiscLine_expansion b c d r
  change quarticDiscLine b c d r = C 4*P^3-Q^2 at he
  rw [he,natDegree_sub_eq_left_of_natDegree_lt hlt,hP₃,
    leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt),leadingCoeff_mul,leadingCoeff_C,
    leadingCoeff_pow,hPl]
  norm_num

end SelmerRank
