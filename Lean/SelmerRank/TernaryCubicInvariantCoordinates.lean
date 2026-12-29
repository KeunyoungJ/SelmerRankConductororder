import SelmerRank.TernaryCubicDiscriminantNormalization
import SelmerRank.DiscriminantInvariantPair

/-! Integral invariants in the actual ternary cubic coordinate order.
The identities are checked
against the Lean discriminant definition. -/
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def ternaryCubic_c4 (a : Fin 10 → R) : R :=
  (1)*a 4^4
  + (-8)*a 3*a 4^2*a 5
  + (16)*a 3^2*a 5^2
  + (24)*a 2*a 4*a 5*a 6
  + (-8)*a 2*a 4^2*a 7
  + (-16)*a 2*a 3*a 5*a 7
  + (24)*a 2*a 3*a 4*a 8
  + (-48)*a 2*a 3^2*a 9
  + (16)*a 2^2*a 7^2
  + (-48)*a 2^2*a 6*a 8
  + (-48)*a 1*a 5^2*a 6
  + (24)*a 1*a 4*a 5*a 7
  + (-8)*a 1*a 4^2*a 8
  + (-16)*a 1*a 3*a 5*a 8
  + (24)*a 1*a 3*a 4*a 9
  + (-16)*a 1*a 2*a 7*a 8
  + (144)*a 1*a 2*a 6*a 9
  + (16)*a 1^2*a 8^2
  + (-48)*a 1^2*a 7*a 9
  + (-48)*a 0*a 5*a 7^2
  + (144)*a 0*a 5*a 6*a 8
  + (24)*a 0*a 4*a 7*a 8
  + (-216)*a 0*a 4*a 6*a 9
  + (-48)*a 0*a 3*a 8^2
  + (144)*a 0*a 3*a 7*a 9

def ternaryCubic_c6 (a : Fin 10 → R) : R :=
  (-1)*a 4^6
  + (12)*a 3*a 4^4*a 5
  + (-48)*a 3^2*a 4^2*a 5^2
  + (64)*a 3^3*a 5^3
  + (-36)*a 2*a 4^3*a 5*a 6
  + (12)*a 2*a 4^4*a 7
  + (144)*a 2*a 3*a 4*a 5^2*a 6
  + (-24)*a 2*a 3*a 4^2*a 5*a 7
  + (-36)*a 2*a 3*a 4^3*a 8
  + (-96)*a 2*a 3^2*a 5^2*a 7
  + (144)*a 2*a 3^2*a 4*a 5*a 8
  + (72)*a 2*a 3^2*a 4^2*a 9
  + (-288)*a 2*a 3^3*a 5*a 9
  + (-216)*a 2^2*a 5^2*a 6^2
  + (144)*a 2^2*a 4*a 5*a 6*a 7
  + (-48)*a 2^2*a 4^2*a 7^2
  + (72)*a 2^2*a 4^2*a 6*a 8
  + (-96)*a 2^2*a 3*a 5*a 7^2
  + (144)*a 2^2*a 3*a 5*a 6*a 8
  + (144)*a 2^2*a 3*a 4*a 7*a 8
  + (-864)*a 2^2*a 3*a 4*a 6*a 9
  + (-216)*a 2^2*a 3^2*a 8^2
  + (576)*a 2^2*a 3^2*a 7*a 9
  + (64)*a 2^3*a 7^3
  + (-288)*a 2^3*a 6*a 7*a 8
  + (864)*a 2^3*a 6^2*a 9
  + (72)*a 1*a 4^2*a 5^2*a 6
  + (-36)*a 1*a 4^3*a 5*a 7
  + (12)*a 1*a 4^4*a 8
  + (-288)*a 1*a 3*a 5^3*a 6
  + (144)*a 1*a 3*a 4*a 5^2*a 7
  + (-24)*a 1*a 3*a 4^2*a 5*a 8
  + (-36)*a 1*a 3*a 4^3*a 9
  + (-96)*a 1*a 3^2*a 5^2*a 8
  + (144)*a 1*a 3^2*a 4*a 5*a 9
  + (144)*a 1*a 2*a 5^2*a 6*a 7
  + (144)*a 1*a 2*a 4*a 5*a 7^2
  + (-720)*a 1*a 2*a 4*a 5*a 6*a 8
  + (-24)*a 1*a 2*a 4^2*a 7*a 8
  + (648)*a 1*a 2*a 4^2*a 6*a 9
  + (-48)*a 1*a 2*a 3*a 5*a 7*a 8
  + (1296)*a 1*a 2*a 3*a 5*a 6*a 9
  + (144)*a 1*a 2*a 3*a 4*a 8^2
  + (-720)*a 1*a 2*a 3*a 4*a 7*a 9
  + (144)*a 1*a 2*a 3^2*a 8*a 9
  + (-96)*a 1*a 2^2*a 7^2*a 8
  + (576)*a 1*a 2^2*a 6*a 8^2
  + (-864)*a 1*a 2^2*a 6*a 7*a 9
  + (-216)*a 1^2*a 5^2*a 7^2
  + (576)*a 1^2*a 5^2*a 6*a 8
  + (144)*a 1^2*a 4*a 5*a 7*a 8
  + (-864)*a 1^2*a 4*a 5*a 6*a 9
  + (-48)*a 1^2*a 4^2*a 8^2
  + (72)*a 1^2*a 4^2*a 7*a 9
  + (-96)*a 1^2*a 3*a 5*a 8^2
  + (144)*a 1^2*a 3*a 5*a 7*a 9
  + (144)*a 1^2*a 3*a 4*a 8*a 9
  + (-216)*a 1^2*a 3^2*a 9^2
  + (-96)*a 1^2*a 2*a 7*a 8^2
  + (576)*a 1^2*a 2*a 7^2*a 9
  + (-864)*a 1^2*a 2*a 6*a 8*a 9
  + (64)*a 1^3*a 8^3
  + (-288)*a 1^3*a 7*a 8*a 9
  + (864)*a 1^3*a 6*a 9^2
  + (864)*a 0*a 5^3*a 6^2
  + (-864)*a 0*a 4*a 5^2*a 6*a 7
  + (72)*a 0*a 4^2*a 5*a 7^2
  + (648)*a 0*a 4^2*a 5*a 6*a 8
  + (-36)*a 0*a 4^3*a 7*a 8
  + (-540)*a 0*a 4^3*a 6*a 9
  + (576)*a 0*a 3*a 5^2*a 7^2
  + (-864)*a 0*a 3*a 5^2*a 6*a 8
  + (-720)*a 0*a 3*a 4*a 5*a 7*a 8
  + (1296)*a 0*a 3*a 4*a 5*a 6*a 9
  + (72)*a 0*a 3*a 4^2*a 8^2
  + (648)*a 0*a 3*a 4^2*a 7*a 9
  + (576)*a 0*a 3^2*a 5*a 8^2
  + (-864)*a 0*a 3^2*a 5*a 7*a 9
  + (-864)*a 0*a 3^2*a 4*a 8*a 9
  + (864)*a 0*a 3^3*a 9^2
  + (-288)*a 0*a 2*a 5*a 7^3
  + (1296)*a 0*a 2*a 5*a 6*a 7*a 8
  + (-3888)*a 0*a 2*a 5*a 6^2*a 9
  + (144)*a 0*a 2*a 4*a 7^2*a 8
  + (-864)*a 0*a 2*a 4*a 6*a 8^2
  + (1296)*a 0*a 2*a 4*a 6*a 7*a 9
  + (144)*a 0*a 2*a 3*a 7*a 8^2
  + (-864)*a 0*a 2*a 3*a 7^2*a 9
  + (1296)*a 0*a 2*a 3*a 6*a 8*a 9
  + (144)*a 0*a 1*a 5*a 7^2*a 8
  + (-864)*a 0*a 1*a 5*a 6*a 8^2
  + (1296)*a 0*a 1*a 5*a 6*a 7*a 9
  + (144)*a 0*a 1*a 4*a 7*a 8^2
  + (-864)*a 0*a 1*a 4*a 7^2*a 9
  + (1296)*a 0*a 1*a 4*a 6*a 8*a 9
  + (-288)*a 0*a 1*a 3*a 8^3
  + (1296)*a 0*a 1*a 3*a 7*a 8*a 9
  + (-3888)*a 0*a 1*a 3*a 6*a 9^2
  + (-216)*a 0^2*a 7^2*a 8^2
  + (864)*a 0^2*a 7^3*a 9
  + (864)*a 0^2*a 6*a 8^3
  + (-3888)*a 0^2*a 6*a 7*a 8*a 9
  + (5832)*a 0^2*a 6^2*a 9^2


theorem ternaryCubic_c4_section (A B : R) :
    ternaryCubic_c4 (ternaryCubicWeierstrass A B)=-48*A := by
  simp [ternaryCubic_c4,ternaryCubicWeierstrass]

theorem ternaryCubic_c6_section (A B : R) :
    ternaryCubic_c6 (ternaryCubicWeierstrass A B)=-864*B := by
  simp [ternaryCubic_c6,ternaryCubicWeierstrass]

def ternaryCubicAStar : MvPolynomial (Fin 10) ℤ := -27*ternaryCubic_c4 X
def ternaryCubicBStar : MvPolynomial (Fin 10) ℤ := -54*ternaryCubic_c6 X

end SelmerRank
