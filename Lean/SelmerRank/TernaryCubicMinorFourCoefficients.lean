import SelmerRank.TernaryCubicMinorFour

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def cubicPenultimateRow_0_0 (a : Fin 10→R) : R :=
  (-24)*a 2^2*a 6 +
  (2)*a 1*a 4^2 +
  (-8)*a 1*a 3*a 5 +
  (16)*a 1*a 2*a 7 +
  (-8)*a 1^2*a 8

def cubicPenultimateRow_0_1 (a : Fin 10→R) : R :=
  (72)*a 5*a 6 +
  (-24)*a 4*a 7 +
  (24)*a 3*a 8

theorem cubicPenultimateRow_0_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 4 0 = (a 0)^0*cubicPenultimateRow_0_0 a + (a 0)^1*cubicPenultimateRow_0_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicPenultimateRow_0_0,cubicPenultimateRow_0_1] ; ring

def cubicPenultimateRow_1_0 (a : Fin 10→R) : R :=
  (4)*a 3*a 4^2 +
  (-16)*a 3^2*a 5 +
  (-48)*a 2*a 4*a 6 +
  (32)*a 2*a 3*a 7 +
  (48)*a 1*a 5*a 6 +
  (-16)*a 1*a 3*a 8

def cubicPenultimateRow_1_1 (a : Fin 10→R) : R :=
  (-48)*a 7^2 +
  (144)*a 6*a 8

theorem cubicPenultimateRow_1_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 4 1 = (a 0)^0*cubicPenultimateRow_1_0 a + (a 0)^1*cubicPenultimateRow_1_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicPenultimateRow_1_0,cubicPenultimateRow_1_1] ; ring

def cubicPenultimateRow_2_0 (a : Fin 10→R) : R :=
  (2)*a 4^3 +
  (-8)*a 3*a 4*a 5 +
  (-24)*a 2*a 5*a 6 +
  (-8)*a 2*a 4*a 7 +
  (24)*a 2*a 3*a 8 +
  (24)*a 1*a 5*a 7 +
  (-8)*a 1*a 4*a 8 +
  (-24)*a 1*a 3*a 9

def cubicPenultimateRow_2_1 (a : Fin 10→R) : R :=
  (-24)*a 7*a 8 +
  (216)*a 6*a 9

theorem cubicPenultimateRow_2_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 4 2 = (a 0)^0*cubicPenultimateRow_2_0 a + (a 0)^1*cubicPenultimateRow_2_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicPenultimateRow_2_0,cubicPenultimateRow_2_1] ; ring

def cubicPenultimateRow_3_0 (a : Fin 10→R) : R :=
  (-18)*a 4^2*a 6 +
  (24)*a 3*a 4*a 7 +
  (-24)*a 3^2*a 8 +
  (-24)*a 1*a 7^2 +
  (72)*a 1*a 6*a 8

theorem cubicPenultimateRow_3_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 4 3 = (a 0)^0*cubicPenultimateRow_3_0 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicPenultimateRow_3_0] ; ring

def cubicPenultimateRow_4_0 (a : Fin 10→R) : R :=
  (-48)*a 4*a 5*a 6 +
  (4)*a 4^2*a 7 +
  (32)*a 3*a 5*a 7 +
  (-48)*a 3^2*a 9 +
  (-16)*a 2*a 7^2 +
  (48)*a 2*a 6*a 8 +
  (-16)*a 1*a 7*a 8 +
  (144)*a 1*a 6*a 9

theorem cubicPenultimateRow_4_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 4 4 = (a 0)^0*cubicPenultimateRow_4_0 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicPenultimateRow_4_0] ; ring

def cubicPenultimateRow_5_0 (a : Fin 10→R) : R :=
  (-24)*a 5^2*a 6 +
  (2)*a 4^2*a 8 +
  (16)*a 3*a 5*a 8 +
  (-24)*a 3*a 4*a 9 +
  (-8)*a 2*a 7*a 8 +
  (72)*a 2*a 6*a 9 +
  (-8)*a 1*a 8^2 +
  (24)*a 1*a 7*a 9

theorem cubicPenultimateRow_5_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 4 5 = (a 0)^0*cubicPenultimateRow_5_0 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicPenultimateRow_5_0] ; ring

end SelmerRank
