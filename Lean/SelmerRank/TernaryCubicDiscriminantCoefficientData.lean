import SelmerRank.TernaryCubicInvariantCoordinates
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def cubicLastRow_0_0 (a : Fin 10→R) : R :=
  (2)*a 2*a 4^2 +
  (-8)*a 2*a 3*a 5 +
  (-8)*a 2^2*a 7 +
  (16)*a 1*a 2*a 8 +
  (-24)*a 1^2*a 9

def cubicLastRow_0_1 (a : Fin 10→R) : R :=
  (24)*a 5*a 7 +
  (-24)*a 4*a 8 +
  (72)*a 3*a 9

theorem cubicLastRow_0_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 5 0 = (a 0)^0*cubicLastRow_0_0 a + (a 0)^1*cubicLastRow_0_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicLastRow_0_0,cubicLastRow_0_1] ; ring

def cubicLastRow_1_0 (a : Fin 10→R) : R :=
  (2)*a 4^3 +
  (-8)*a 3*a 4*a 5 +
  (-24)*a 2*a 5*a 6 +
  (-8)*a 2*a 4*a 7 +
  (24)*a 2*a 3*a 8 +
  (24)*a 1*a 5*a 7 +
  (-8)*a 1*a 4*a 8 +
  (-24)*a 1*a 3*a 9

def cubicLastRow_1_1 (a : Fin 10→R) : R :=
  (-24)*a 7*a 8 +
  (216)*a 6*a 9

theorem cubicLastRow_1_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 5 1 = (a 0)^0*cubicLastRow_1_0 a + (a 0)^1*cubicLastRow_1_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicLastRow_1_0,cubicLastRow_1_1] ; ring

def cubicLastRow_2_0 (a : Fin 10→R) : R :=
  (4)*a 4^2*a 5 +
  (-16)*a 3*a 5^2 +
  (-16)*a 2*a 5*a 7 +
  (48)*a 2*a 3*a 9 +
  (32)*a 1*a 5*a 8 +
  (-48)*a 1*a 4*a 9

def cubicLastRow_2_1 (a : Fin 10→R) : R :=
  (-48)*a 8^2 +
  (144)*a 7*a 9

theorem cubicLastRow_2_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 5 2 = (a 0)^0*cubicLastRow_2_0 a + (a 0)^1*cubicLastRow_2_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicLastRow_2_0,cubicLastRow_2_1] ; ring

def cubicLastRow_3_0 (a : Fin 10→R) : R :=
  (-24)*a 4*a 5*a 6 +
  (2)*a 4^2*a 7 +
  (16)*a 3*a 5*a 7 +
  (-24)*a 3^2*a 9 +
  (-8)*a 2*a 7^2 +
  (24)*a 2*a 6*a 8 +
  (-8)*a 1*a 7*a 8 +
  (72)*a 1*a 6*a 9

theorem cubicLastRow_3_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 5 3 = (a 0)^0*cubicLastRow_3_0 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicLastRow_3_0] ; ring

def cubicLastRow_4_0 (a : Fin 10→R) : R :=
  (-48)*a 5^2*a 6 +
  (4)*a 4^2*a 8 +
  (32)*a 3*a 5*a 8 +
  (-48)*a 3*a 4*a 9 +
  (-16)*a 2*a 7*a 8 +
  (144)*a 2*a 6*a 9 +
  (-16)*a 1*a 8^2 +
  (48)*a 1*a 7*a 9

theorem cubicLastRow_4_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 5 4 = (a 0)^0*cubicLastRow_4_0 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicLastRow_4_0] ; ring

def cubicLastRow_5_0 (a : Fin 10→R) : R :=
  (-24)*a 5^2*a 7 +
  (24)*a 4*a 5*a 8 +
  (-18)*a 4^2*a 9 +
  (-24)*a 2*a 8^2 +
  (72)*a 2*a 7*a 9

theorem cubicLastRow_5_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 5 5 = (a 0)^0*cubicLastRow_5_0 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicLastRow_5_0] ; ring

def cubicC4_0 (a : Fin 10→R) : R :=
  (1)*a 4^4 +
  (-8)*a 3*a 4^2*a 5 +
  (16)*a 3^2*a 5^2 +
  (24)*a 2*a 4*a 5*a 6 +
  (-8)*a 2*a 4^2*a 7 +
  (-16)*a 2*a 3*a 5*a 7 +
  (24)*a 2*a 3*a 4*a 8 +
  (-48)*a 2*a 3^2*a 9 +
  (16)*a 2^2*a 7^2 +
  (-48)*a 2^2*a 6*a 8 +
  (-48)*a 1*a 5^2*a 6 +
  (24)*a 1*a 4*a 5*a 7 +
  (-8)*a 1*a 4^2*a 8 +
  (-16)*a 1*a 3*a 5*a 8 +
  (24)*a 1*a 3*a 4*a 9 +
  (-16)*a 1*a 2*a 7*a 8 +
  (144)*a 1*a 2*a 6*a 9 +
  (16)*a 1^2*a 8^2 +
  (-48)*a 1^2*a 7*a 9

def cubicC4_1 (a : Fin 10→R) : R :=
  (-48)*a 5*a 7^2 +
  (144)*a 5*a 6*a 8 +
  (24)*a 4*a 7*a 8 +
  (-216)*a 4*a 6*a 9 +
  (-48)*a 3*a 8^2 +
  (144)*a 3*a 7*a 9

theorem cubicC4_decomp (a : Fin 10→R) : ternaryCubic_c4 a = (a 0)^0*cubicC4_0 a + (a 0)^1*cubicC4_1 a := by
  simp [ternaryCubic_c4,cubicC4_0,cubicC4_1] ; ring

def cubicC6_0 (a : Fin 10→R) : R :=
  (-1)*a 4^6 +
  (12)*a 3*a 4^4*a 5 +
  (-48)*a 3^2*a 4^2*a 5^2 +
  (64)*a 3^3*a 5^3 +
  (-36)*a 2*a 4^3*a 5*a 6 +
  (12)*a 2*a 4^4*a 7 +
  (144)*a 2*a 3*a 4*a 5^2*a 6 +
  (-24)*a 2*a 3*a 4^2*a 5*a 7 +
  (-36)*a 2*a 3*a 4^3*a 8 +
  (-96)*a 2*a 3^2*a 5^2*a 7 +
  (144)*a 2*a 3^2*a 4*a 5*a 8 +
  (72)*a 2*a 3^2*a 4^2*a 9 +
  (-288)*a 2*a 3^3*a 5*a 9 +
  (-216)*a 2^2*a 5^2*a 6^2 +
  (144)*a 2^2*a 4*a 5*a 6*a 7 +
  (-48)*a 2^2*a 4^2*a 7^2 +
  (72)*a 2^2*a 4^2*a 6*a 8 +
  (-96)*a 2^2*a 3*a 5*a 7^2 +
  (144)*a 2^2*a 3*a 5*a 6*a 8 +
  (144)*a 2^2*a 3*a 4*a 7*a 8 +
  (-864)*a 2^2*a 3*a 4*a 6*a 9 +
  (-216)*a 2^2*a 3^2*a 8^2 +
  (576)*a 2^2*a 3^2*a 7*a 9 +
  (64)*a 2^3*a 7^3 +
  (-288)*a 2^3*a 6*a 7*a 8 +
  (864)*a 2^3*a 6^2*a 9 +
  (72)*a 1*a 4^2*a 5^2*a 6 +
  (-36)*a 1*a 4^3*a 5*a 7 +
  (12)*a 1*a 4^4*a 8 +
  (-288)*a 1*a 3*a 5^3*a 6 +
  (144)*a 1*a 3*a 4*a 5^2*a 7 +
  (-24)*a 1*a 3*a 4^2*a 5*a 8 +
  (-36)*a 1*a 3*a 4^3*a 9 +
  (-96)*a 1*a 3^2*a 5^2*a 8 +
  (144)*a 1*a 3^2*a 4*a 5*a 9 +
  (144)*a 1*a 2*a 5^2*a 6*a 7 +
  (144)*a 1*a 2*a 4*a 5*a 7^2 +
  (-720)*a 1*a 2*a 4*a 5*a 6*a 8 +
  (-24)*a 1*a 2*a 4^2*a 7*a 8 +
  (648)*a 1*a 2*a 4^2*a 6*a 9 +
  (-48)*a 1*a 2*a 3*a 5*a 7*a 8 +
  (1296)*a 1*a 2*a 3*a 5*a 6*a 9 +
  (144)*a 1*a 2*a 3*a 4*a 8^2 +
  (-720)*a 1*a 2*a 3*a 4*a 7*a 9 +
  (144)*a 1*a 2*a 3^2*a 8*a 9 +
  (-96)*a 1*a 2^2*a 7^2*a 8 +
  (576)*a 1*a 2^2*a 6*a 8^2 +
  (-864)*a 1*a 2^2*a 6*a 7*a 9 +
  (-216)*a 1^2*a 5^2*a 7^2 +
  (576)*a 1^2*a 5^2*a 6*a 8 +
  (144)*a 1^2*a 4*a 5*a 7*a 8 +
  (-864)*a 1^2*a 4*a 5*a 6*a 9 +
  (-48)*a 1^2*a 4^2*a 8^2 +
  (72)*a 1^2*a 4^2*a 7*a 9 +
  (-96)*a 1^2*a 3*a 5*a 8^2 +
  (144)*a 1^2*a 3*a 5*a 7*a 9 +
  (144)*a 1^2*a 3*a 4*a 8*a 9 +
  (-216)*a 1^2*a 3^2*a 9^2 +
  (-96)*a 1^2*a 2*a 7*a 8^2 +
  (576)*a 1^2*a 2*a 7^2*a 9 +
  (-864)*a 1^2*a 2*a 6*a 8*a 9 +
  (64)*a 1^3*a 8^3 +
  (-288)*a 1^3*a 7*a 8*a 9 +
  (864)*a 1^3*a 6*a 9^2

def cubicC6_1 (a : Fin 10→R) : R :=
  (864)*a 5^3*a 6^2 +
  (-864)*a 4*a 5^2*a 6*a 7 +
  (72)*a 4^2*a 5*a 7^2 +
  (648)*a 4^2*a 5*a 6*a 8 +
  (-36)*a 4^3*a 7*a 8 +
  (-540)*a 4^3*a 6*a 9 +
  (576)*a 3*a 5^2*a 7^2 +
  (-864)*a 3*a 5^2*a 6*a 8 +
  (-720)*a 3*a 4*a 5*a 7*a 8 +
  (1296)*a 3*a 4*a 5*a 6*a 9 +
  (72)*a 3*a 4^2*a 8^2 +
  (648)*a 3*a 4^2*a 7*a 9 +
  (576)*a 3^2*a 5*a 8^2 +
  (-864)*a 3^2*a 5*a 7*a 9 +
  (-864)*a 3^2*a 4*a 8*a 9 +
  (864)*a 3^3*a 9^2 +
  (-288)*a 2*a 5*a 7^3 +
  (1296)*a 2*a 5*a 6*a 7*a 8 +
  (-3888)*a 2*a 5*a 6^2*a 9 +
  (144)*a 2*a 4*a 7^2*a 8 +
  (-864)*a 2*a 4*a 6*a 8^2 +
  (1296)*a 2*a 4*a 6*a 7*a 9 +
  (144)*a 2*a 3*a 7*a 8^2 +
  (-864)*a 2*a 3*a 7^2*a 9 +
  (1296)*a 2*a 3*a 6*a 8*a 9 +
  (144)*a 1*a 5*a 7^2*a 8 +
  (-864)*a 1*a 5*a 6*a 8^2 +
  (1296)*a 1*a 5*a 6*a 7*a 9 +
  (144)*a 1*a 4*a 7*a 8^2 +
  (-864)*a 1*a 4*a 7^2*a 9 +
  (1296)*a 1*a 4*a 6*a 8*a 9 +
  (-288)*a 1*a 3*a 8^3 +
  (1296)*a 1*a 3*a 7*a 8*a 9 +
  (-3888)*a 1*a 3*a 6*a 9^2

def cubicC6_2 (a : Fin 10→R) : R :=
  (-216)*a 7^2*a 8^2 +
  (864)*a 7^3*a 9 +
  (864)*a 6*a 8^3 +
  (-3888)*a 6*a 7*a 8*a 9 +
  (5832)*a 6^2*a 9^2

theorem cubicC6_decomp (a : Fin 10→R) : ternaryCubic_c6 a = (a 0)^0*cubicC6_0 a + (a 0)^1*cubicC6_1 a + (a 0)^2*cubicC6_2 a := by
  simp [ternaryCubic_c6,cubicC6_0,cubicC6_1,cubicC6_2] ; ring

def cubicLastRow_0_0_a1_0 (a : Fin 10→R) : R :=
  (2)*a 2*a 4^2 +
  (-8)*a 2*a 3*a 5 +
  (-8)*a 2^2*a 7

def cubicLastRow_0_0_a1_1 (a : Fin 10→R) : R :=
  (16)*a 2*a 8

def cubicLastRow_0_0_a1_2 (a : Fin 10→R) : R :=
  (-24)*a 9

theorem cubicLastRow_0_0_a1_decomp (a : Fin 10→R) : cubicLastRow_0_0 a = (a 1)^0*cubicLastRow_0_0_a1_0 a + (a 1)^1*cubicLastRow_0_0_a1_1 a + (a 1)^2*cubicLastRow_0_0_a1_2 a := by
  simp [cubicLastRow_0_0,cubicLastRow_0_0_a1_0,cubicLastRow_0_0_a1_1,cubicLastRow_0_0_a1_2] ; ring

def cubicLastRow_0_1_a1_0 (a : Fin 10→R) : R :=
  (24)*a 5*a 7 +
  (-24)*a 4*a 8 +
  (72)*a 3*a 9

theorem cubicLastRow_0_1_a1_decomp (a : Fin 10→R) : cubicLastRow_0_1 a = (a 1)^0*cubicLastRow_0_1_a1_0 a := by
  simp [cubicLastRow_0_1,cubicLastRow_0_1_a1_0]

def cubicLastRow_1_0_a1_0 (a : Fin 10→R) : R :=
  (2)*a 4^3 +
  (-8)*a 3*a 4*a 5 +
  (-24)*a 2*a 5*a 6 +
  (-8)*a 2*a 4*a 7 +
  (24)*a 2*a 3*a 8

def cubicLastRow_1_0_a1_1 (a : Fin 10→R) : R :=
  (24)*a 5*a 7 +
  (-8)*a 4*a 8 +
  (-24)*a 3*a 9

theorem cubicLastRow_1_0_a1_decomp (a : Fin 10→R) : cubicLastRow_1_0 a = (a 1)^0*cubicLastRow_1_0_a1_0 a + (a 1)^1*cubicLastRow_1_0_a1_1 a := by
  simp [cubicLastRow_1_0,cubicLastRow_1_0_a1_0,cubicLastRow_1_0_a1_1] ; ring

def cubicLastRow_1_1_a1_0 (a : Fin 10→R) : R :=
  (-24)*a 7*a 8 +
  (216)*a 6*a 9

theorem cubicLastRow_1_1_a1_decomp (a : Fin 10→R) : cubicLastRow_1_1 a = (a 1)^0*cubicLastRow_1_1_a1_0 a := by
  simp [cubicLastRow_1_1,cubicLastRow_1_1_a1_0]

def cubicLastRow_2_0_a1_0 (a : Fin 10→R) : R :=
  (4)*a 4^2*a 5 +
  (-16)*a 3*a 5^2 +
  (-16)*a 2*a 5*a 7 +
  (48)*a 2*a 3*a 9

def cubicLastRow_2_0_a1_1 (a : Fin 10→R) : R :=
  (32)*a 5*a 8 +
  (-48)*a 4*a 9

theorem cubicLastRow_2_0_a1_decomp (a : Fin 10→R) : cubicLastRow_2_0 a = (a 1)^0*cubicLastRow_2_0_a1_0 a + (a 1)^1*cubicLastRow_2_0_a1_1 a := by
  simp [cubicLastRow_2_0,cubicLastRow_2_0_a1_0,cubicLastRow_2_0_a1_1] ; ring

def cubicLastRow_2_1_a1_0 (a : Fin 10→R) : R :=
  (-48)*a 8^2 +
  (144)*a 7*a 9

theorem cubicLastRow_2_1_a1_decomp (a : Fin 10→R) : cubicLastRow_2_1 a = (a 1)^0*cubicLastRow_2_1_a1_0 a := by
  simp [cubicLastRow_2_1,cubicLastRow_2_1_a1_0]

def cubicLastRow_3_0_a1_0 (a : Fin 10→R) : R :=
  (-24)*a 4*a 5*a 6 +
  (2)*a 4^2*a 7 +
  (16)*a 3*a 5*a 7 +
  (-24)*a 3^2*a 9 +
  (-8)*a 2*a 7^2 +
  (24)*a 2*a 6*a 8

def cubicLastRow_3_0_a1_1 (a : Fin 10→R) : R :=
  (-8)*a 7*a 8 +
  (72)*a 6*a 9

theorem cubicLastRow_3_0_a1_decomp (a : Fin 10→R) : cubicLastRow_3_0 a = (a 1)^0*cubicLastRow_3_0_a1_0 a + (a 1)^1*cubicLastRow_3_0_a1_1 a := by
  simp [cubicLastRow_3_0,cubicLastRow_3_0_a1_0,cubicLastRow_3_0_a1_1] ; ring

def cubicLastRow_4_0_a1_0 (a : Fin 10→R) : R :=
  (-48)*a 5^2*a 6 +
  (4)*a 4^2*a 8 +
  (32)*a 3*a 5*a 8 +
  (-48)*a 3*a 4*a 9 +
  (-16)*a 2*a 7*a 8 +
  (144)*a 2*a 6*a 9

def cubicLastRow_4_0_a1_1 (a : Fin 10→R) : R :=
  (-16)*a 8^2 +
  (48)*a 7*a 9

theorem cubicLastRow_4_0_a1_decomp (a : Fin 10→R) : cubicLastRow_4_0 a = (a 1)^0*cubicLastRow_4_0_a1_0 a + (a 1)^1*cubicLastRow_4_0_a1_1 a := by
  simp [cubicLastRow_4_0,cubicLastRow_4_0_a1_0,cubicLastRow_4_0_a1_1] ; ring

def cubicLastRow_5_0_a1_0 (a : Fin 10→R) : R :=
  (-24)*a 5^2*a 7 +
  (24)*a 4*a 5*a 8 +
  (-18)*a 4^2*a 9 +
  (-24)*a 2*a 8^2 +
  (72)*a 2*a 7*a 9

theorem cubicLastRow_5_0_a1_decomp (a : Fin 10→R) : cubicLastRow_5_0 a = (a 1)^0*cubicLastRow_5_0_a1_0 a := by
  simp [cubicLastRow_5_0,cubicLastRow_5_0_a1_0]

def cubicC4_0_a1_0 (a : Fin 10→R) : R :=
  (1)*a 4^4 +
  (-8)*a 3*a 4^2*a 5 +
  (16)*a 3^2*a 5^2 +
  (24)*a 2*a 4*a 5*a 6 +
  (-8)*a 2*a 4^2*a 7 +
  (-16)*a 2*a 3*a 5*a 7 +
  (24)*a 2*a 3*a 4*a 8 +
  (-48)*a 2*a 3^2*a 9 +
  (16)*a 2^2*a 7^2 +
  (-48)*a 2^2*a 6*a 8

def cubicC4_0_a1_1 (a : Fin 10→R) : R :=
  (-48)*a 5^2*a 6 +
  (24)*a 4*a 5*a 7 +
  (-8)*a 4^2*a 8 +
  (-16)*a 3*a 5*a 8 +
  (24)*a 3*a 4*a 9 +
  (-16)*a 2*a 7*a 8 +
  (144)*a 2*a 6*a 9

def cubicC4_0_a1_2 (a : Fin 10→R) : R :=
  (16)*a 8^2 +
  (-48)*a 7*a 9

theorem cubicC4_0_a1_decomp (a : Fin 10→R) : cubicC4_0 a = (a 1)^0*cubicC4_0_a1_0 a + (a 1)^1*cubicC4_0_a1_1 a + (a 1)^2*cubicC4_0_a1_2 a := by
  simp [cubicC4_0,cubicC4_0_a1_0,cubicC4_0_a1_1,cubicC4_0_a1_2] ; ring

def cubicC4_1_a1_0 (a : Fin 10→R) : R :=
  (-48)*a 5*a 7^2 +
  (144)*a 5*a 6*a 8 +
  (24)*a 4*a 7*a 8 +
  (-216)*a 4*a 6*a 9 +
  (-48)*a 3*a 8^2 +
  (144)*a 3*a 7*a 9

theorem cubicC4_1_a1_decomp (a : Fin 10→R) : cubicC4_1 a = (a 1)^0*cubicC4_1_a1_0 a := by
  simp [cubicC4_1,cubicC4_1_a1_0]

def cubicC6_0_a1_0 (a : Fin 10→R) : R :=
  (-1)*a 4^6 +
  (12)*a 3*a 4^4*a 5 +
  (-48)*a 3^2*a 4^2*a 5^2 +
  (64)*a 3^3*a 5^3 +
  (-36)*a 2*a 4^3*a 5*a 6 +
  (12)*a 2*a 4^4*a 7 +
  (144)*a 2*a 3*a 4*a 5^2*a 6 +
  (-24)*a 2*a 3*a 4^2*a 5*a 7 +
  (-36)*a 2*a 3*a 4^3*a 8 +
  (-96)*a 2*a 3^2*a 5^2*a 7 +
  (144)*a 2*a 3^2*a 4*a 5*a 8 +
  (72)*a 2*a 3^2*a 4^2*a 9 +
  (-288)*a 2*a 3^3*a 5*a 9 +
  (-216)*a 2^2*a 5^2*a 6^2 +
  (144)*a 2^2*a 4*a 5*a 6*a 7 +
  (-48)*a 2^2*a 4^2*a 7^2 +
  (72)*a 2^2*a 4^2*a 6*a 8 +
  (-96)*a 2^2*a 3*a 5*a 7^2 +
  (144)*a 2^2*a 3*a 5*a 6*a 8 +
  (144)*a 2^2*a 3*a 4*a 7*a 8 +
  (-864)*a 2^2*a 3*a 4*a 6*a 9 +
  (-216)*a 2^2*a 3^2*a 8^2 +
  (576)*a 2^2*a 3^2*a 7*a 9 +
  (64)*a 2^3*a 7^3 +
  (-288)*a 2^3*a 6*a 7*a 8 +
  (864)*a 2^3*a 6^2*a 9

def cubicC6_0_a1_1 (a : Fin 10→R) : R :=
  (72)*a 4^2*a 5^2*a 6 +
  (-36)*a 4^3*a 5*a 7 +
  (12)*a 4^4*a 8 +
  (-288)*a 3*a 5^3*a 6 +
  (144)*a 3*a 4*a 5^2*a 7 +
  (-24)*a 3*a 4^2*a 5*a 8 +
  (-36)*a 3*a 4^3*a 9 +
  (-96)*a 3^2*a 5^2*a 8 +
  (144)*a 3^2*a 4*a 5*a 9 +
  (144)*a 2*a 5^2*a 6*a 7 +
  (144)*a 2*a 4*a 5*a 7^2 +
  (-720)*a 2*a 4*a 5*a 6*a 8 +
  (-24)*a 2*a 4^2*a 7*a 8 +
  (648)*a 2*a 4^2*a 6*a 9 +
  (-48)*a 2*a 3*a 5*a 7*a 8 +
  (1296)*a 2*a 3*a 5*a 6*a 9 +
  (144)*a 2*a 3*a 4*a 8^2 +
  (-720)*a 2*a 3*a 4*a 7*a 9 +
  (144)*a 2*a 3^2*a 8*a 9 +
  (-96)*a 2^2*a 7^2*a 8 +
  (576)*a 2^2*a 6*a 8^2 +
  (-864)*a 2^2*a 6*a 7*a 9

def cubicC6_0_a1_2 (a : Fin 10→R) : R :=
  (-216)*a 5^2*a 7^2 +
  (576)*a 5^2*a 6*a 8 +
  (144)*a 4*a 5*a 7*a 8 +
  (-864)*a 4*a 5*a 6*a 9 +
  (-48)*a 4^2*a 8^2 +
  (72)*a 4^2*a 7*a 9 +
  (-96)*a 3*a 5*a 8^2 +
  (144)*a 3*a 5*a 7*a 9 +
  (144)*a 3*a 4*a 8*a 9 +
  (-216)*a 3^2*a 9^2 +
  (-96)*a 2*a 7*a 8^2 +
  (576)*a 2*a 7^2*a 9 +
  (-864)*a 2*a 6*a 8*a 9

def cubicC6_0_a1_3 (a : Fin 10→R) : R :=
  (64)*a 8^3 +
  (-288)*a 7*a 8*a 9 +
  (864)*a 6*a 9^2

theorem cubicC6_0_a1_decomp (a : Fin 10→R) : cubicC6_0 a = (a 1)^0*cubicC6_0_a1_0 a + (a 1)^1*cubicC6_0_a1_1 a + (a 1)^2*cubicC6_0_a1_2 a + (a 1)^3*cubicC6_0_a1_3 a := by
  simp [cubicC6_0,cubicC6_0_a1_0,cubicC6_0_a1_1,cubicC6_0_a1_2,cubicC6_0_a1_3] ; ring

def cubicC6_1_a1_0 (a : Fin 10→R) : R :=
  (864)*a 5^3*a 6^2 +
  (-864)*a 4*a 5^2*a 6*a 7 +
  (72)*a 4^2*a 5*a 7^2 +
  (648)*a 4^2*a 5*a 6*a 8 +
  (-36)*a 4^3*a 7*a 8 +
  (-540)*a 4^3*a 6*a 9 +
  (576)*a 3*a 5^2*a 7^2 +
  (-864)*a 3*a 5^2*a 6*a 8 +
  (-720)*a 3*a 4*a 5*a 7*a 8 +
  (1296)*a 3*a 4*a 5*a 6*a 9 +
  (72)*a 3*a 4^2*a 8^2 +
  (648)*a 3*a 4^2*a 7*a 9 +
  (576)*a 3^2*a 5*a 8^2 +
  (-864)*a 3^2*a 5*a 7*a 9 +
  (-864)*a 3^2*a 4*a 8*a 9 +
  (864)*a 3^3*a 9^2 +
  (-288)*a 2*a 5*a 7^3 +
  (1296)*a 2*a 5*a 6*a 7*a 8 +
  (-3888)*a 2*a 5*a 6^2*a 9 +
  (144)*a 2*a 4*a 7^2*a 8 +
  (-864)*a 2*a 4*a 6*a 8^2 +
  (1296)*a 2*a 4*a 6*a 7*a 9 +
  (144)*a 2*a 3*a 7*a 8^2 +
  (-864)*a 2*a 3*a 7^2*a 9 +
  (1296)*a 2*a 3*a 6*a 8*a 9

def cubicC6_1_a1_1 (a : Fin 10→R) : R :=
  (144)*a 5*a 7^2*a 8 +
  (-864)*a 5*a 6*a 8^2 +
  (1296)*a 5*a 6*a 7*a 9 +
  (144)*a 4*a 7*a 8^2 +
  (-864)*a 4*a 7^2*a 9 +
  (1296)*a 4*a 6*a 8*a 9 +
  (-288)*a 3*a 8^3 +
  (1296)*a 3*a 7*a 8*a 9 +
  (-3888)*a 3*a 6*a 9^2

theorem cubicC6_1_a1_decomp (a : Fin 10→R) : cubicC6_1 a = (a 1)^0*cubicC6_1_a1_0 a + (a 1)^1*cubicC6_1_a1_1 a := by
  simp [cubicC6_1,cubicC6_1_a1_0,cubicC6_1_a1_1] ; ring

def cubicC6_2_a1_0 (a : Fin 10→R) : R :=
  (-216)*a 7^2*a 8^2 +
  (864)*a 7^3*a 9 +
  (864)*a 6*a 8^3 +
  (-3888)*a 6*a 7*a 8*a 9 +
  (5832)*a 6^2*a 9^2

theorem cubicC6_2_a1_decomp (a : Fin 10→R) : cubicC6_2 a = (a 1)^0*cubicC6_2_a1_0 a := by
  simp [cubicC6_2,cubicC6_2_a1_0]

end SelmerRank
