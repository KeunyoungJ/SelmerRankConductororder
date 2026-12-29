import SelmerRank.TernaryCubicAction
import Mathlib.Algebra.MvPolynomial.PDeriv

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped Classical

namespace SelmerRank

variable {F : Type} [CommRing F]

/-- The coefficient order 111,112,113,122,123,133,222,223,233,333
used by the cubic cusp weights. -/
def ternaryCubicOfCoeffs (a : Fin 10 → F) : MvPolynomial (Fin 3) F :=
  C (a 0)*X 0^3 + C (a 1)*X 0^2*X 1 + C (a 2)*X 0^2*X 2 +
    C (a 3)*X 0*X 1^2 + C (a 4)*X 0*X 1*X 2 + C (a 5)*X 0*X 2^2 +
    C (a 6)*X 1^3 + C (a 7)*X 1^2*X 2 + C (a 8)*X 1*X 2^2 + C (a 9)*X 2^3

theorem ternaryCubic_eval (a : Fin 10 → F) (x y z : F) :
    MvPolynomial.eval ![x,y,z] (ternaryCubicOfCoeffs a) =
      a 0*x^3+a 1*x^2*y+a 2*x^2*z+a 3*x*y^2+a 4*x*y*z+a 5*x*z^2+
        a 6*y^3+a 7*y^2*z+a 8*y*z^2+a 9*z^3 := by
  simp [ternaryCubicOfCoeffs]

/-- The first forbidden pattern makes the rational point [1:0:0]
singular in the homogeneous cubic. -/
theorem ternaryCubic_singular_at_first (a : Fin 10 → F) (h0 : a 0=0) (h1 : a 1=0) (h2 : a 2=0) :
    MvPolynomial.eval ![(1:F),0,0] (ternaryCubicOfCoeffs a) = 0 ∧
      ∀ i : Fin 3, MvPolynomial.eval ![(1:F),0,0] (pderiv i (ternaryCubicOfCoeffs a))=0 := by
  refine ⟨by simp [ternaryCubicOfCoeffs,h0],?_⟩
  intro i
  fin_cases i <;> simp [ternaryCubicOfCoeffs,h0,h1,h2]

/-- In the second pattern the hyperplane z=0 is either a component or
meets the cubic only at the first rational point with equation a₆ y³. -/
theorem ternaryCubic_flex_section (a : Fin 10 → F) (h0 : a 0=0) (h1 : a 1=0) (h3 : a 3=0) (x y : F) :
    MvPolynomial.eval ![x,y,(0:F)] (ternaryCubicOfCoeffs a) = a 6*y^3 := by
  rw [ternaryCubic_eval]
  simp [h0,h1,h3]

variable [IsDomain F]

theorem ternaryCubic_flex_section_support (a : Fin 10 → F) (h0 : a 0=0) (h1 : a 1=0)
    (h3 : a 3=0) (h6 : a 6≠0) (x y : F) :
    MvPolynomial.eval ![x,y,(0:F)] (ternaryCubicOfCoeffs a) = 0 ↔ y=0 := by
  rw [ternaryCubic_flex_section a h0 h1 h3 x y,mul_eq_zero,pow_eq_zero_iff (by decide : (3:ℕ)≠0)]
  simp [h6]

end SelmerRank
