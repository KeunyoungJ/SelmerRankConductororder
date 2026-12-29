import SelmerRank.TernaryCubicMinorThree

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def cubicMinor_012_0 (a : Fin 10→R) : R :=
  (-4)*a 2^2*a 3 +
  (4)*a 1*a 2*a 4 +
  (-4)*a 1^2*a 5

def cubicMinor_012_1 (a : Fin 10→R) : R :=
  (-3)*a 4^2 +
  (12)*a 3*a 5

theorem cubicMinor_012_decomp (a : Fin 10→R) : cubicMinor_012_poly a = (a 0)^0*cubicMinor_012_0 a + (a 0)^1*cubicMinor_012_1 a := by
  simp [cubicMinor_012_poly,cubicMinor_012_0,cubicMinor_012_1] ; ring

def cubicMinor_013_0 (a : Fin 10→R) : R :=
  (-2)*a 2*a 3^2 +
  (1)*a 1*a 3*a 4 +
  (6)*a 1*a 2*a 6 +
  (-2)*a 1^2*a 7

def cubicMinor_013_1 (a : Fin 10→R) : R :=
  (-9)*a 4*a 6 +
  (6)*a 3*a 7

theorem cubicMinor_013_decomp (a : Fin 10→R) : cubicMinor_013_poly a = (a 0)^0*cubicMinor_013_0 a + (a 0)^1*cubicMinor_013_1 a := by
  simp [cubicMinor_013_poly,cubicMinor_013_0,cubicMinor_013_1] ; ring

def cubicMinor_014_0 (a : Fin 10→R) : R :=
  (-2)*a 2*a 3*a 4 +
  (1)*a 1*a 4^2 +
  (4)*a 1*a 2*a 7 +
  (-4)*a 1^2*a 8

def cubicMinor_014_1 (a : Fin 10→R) : R :=
  (-6)*a 4*a 7 +
  (12)*a 3*a 8

theorem cubicMinor_014_decomp (a : Fin 10→R) : cubicMinor_014_poly a = (a 0)^0*cubicMinor_014_0 a + (a 0)^1*cubicMinor_014_1 a := by
  simp [cubicMinor_014_poly,cubicMinor_014_0,cubicMinor_014_1] ; ring

def cubicMinor_015_0 (a : Fin 10→R) : R :=
  (-2)*a 2*a 3*a 5 +
  (1)*a 1*a 4*a 5 +
  (2)*a 1*a 2*a 8 +
  (-6)*a 1^2*a 9

def cubicMinor_015_1 (a : Fin 10→R) : R :=
  (-3)*a 4*a 8 +
  (18)*a 3*a 9

theorem cubicMinor_015_decomp (a : Fin 10→R) : cubicMinor_015_poly a = (a 0)^0*cubicMinor_015_0 a + (a 0)^1*cubicMinor_015_1 a := by
  simp [cubicMinor_015_poly,cubicMinor_015_0,cubicMinor_015_1] ; ring

def cubicMinor_023_0 (a : Fin 10→R) : R :=
  (-1)*a 2*a 3*a 4 +
  (6)*a 2^2*a 6 +
  (2)*a 1*a 3*a 5 +
  (-2)*a 1*a 2*a 7

def cubicMinor_023_1 (a : Fin 10→R) : R :=
  (-18)*a 5*a 6 +
  (3)*a 4*a 7

theorem cubicMinor_023_decomp (a : Fin 10→R) : cubicMinor_023_poly a = (a 0)^0*cubicMinor_023_0 a + (a 0)^1*cubicMinor_023_1 a := by
  simp [cubicMinor_023_poly,cubicMinor_023_0,cubicMinor_023_1] ; ring

def cubicMinor_024_0 (a : Fin 10→R) : R :=
  (-1)*a 2*a 4^2 +
  (4)*a 2^2*a 7 +
  (2)*a 1*a 4*a 5 +
  (-4)*a 1*a 2*a 8

def cubicMinor_024_1 (a : Fin 10→R) : R :=
  (-12)*a 5*a 7 +
  (6)*a 4*a 8

theorem cubicMinor_024_decomp (a : Fin 10→R) : cubicMinor_024_poly a = (a 0)^0*cubicMinor_024_0 a + (a 0)^1*cubicMinor_024_1 a := by
  simp [cubicMinor_024_poly,cubicMinor_024_0,cubicMinor_024_1] ; ring

def cubicMinor_025_0 (a : Fin 10→R) : R :=
  (-1)*a 2*a 4*a 5 +
  (2)*a 2^2*a 8 +
  (2)*a 1*a 5^2 +
  (-6)*a 1*a 2*a 9

def cubicMinor_025_1 (a : Fin 10→R) : R :=
  (-6)*a 5*a 8 +
  (9)*a 4*a 9

theorem cubicMinor_025_decomp (a : Fin 10→R) : cubicMinor_025_poly a = (a 0)^0*cubicMinor_025_0 a + (a 0)^1*cubicMinor_025_1 a := by
  simp [cubicMinor_025_poly,cubicMinor_025_0,cubicMinor_025_1] ; ring

def cubicMinor_034_0 (a : Fin 10→R) : R :=
  (-3)*a 2*a 4*a 6 +
  (2)*a 2*a 3*a 7 +
  (1)*a 1*a 4*a 7 +
  (-2)*a 1*a 3*a 8

def cubicMinor_034_1 (a : Fin 10→R) : R :=
  (-6)*a 7^2 +
  (18)*a 6*a 8

theorem cubicMinor_034_decomp (a : Fin 10→R) : cubicMinor_034_poly a = (a 0)^0*cubicMinor_034_0 a + (a 0)^1*cubicMinor_034_1 a := by
  simp [cubicMinor_034_poly,cubicMinor_034_0,cubicMinor_034_1] ; ring

def cubicMinor_035_0 (a : Fin 10→R) : R :=
  (-3)*a 2*a 5*a 6 +
  (1)*a 2*a 3*a 8 +
  (1)*a 1*a 5*a 7 +
  (-3)*a 1*a 3*a 9

def cubicMinor_035_1 (a : Fin 10→R) : R :=
  (-3)*a 7*a 8 +
  (27)*a 6*a 9

theorem cubicMinor_035_decomp (a : Fin 10→R) : cubicMinor_035_poly a = (a 0)^0*cubicMinor_035_0 a + (a 0)^1*cubicMinor_035_1 a := by
  simp [cubicMinor_035_poly,cubicMinor_035_0,cubicMinor_035_1] ; ring

def cubicMinor_045_0 (a : Fin 10→R) : R :=
  (-2)*a 2*a 5*a 7 +
  (1)*a 2*a 4*a 8 +
  (2)*a 1*a 5*a 8 +
  (-3)*a 1*a 4*a 9

def cubicMinor_045_1 (a : Fin 10→R) : R :=
  (-6)*a 8^2 +
  (18)*a 7*a 9

theorem cubicMinor_045_decomp (a : Fin 10→R) : cubicMinor_045_poly a = (a 0)^0*cubicMinor_045_0 a + (a 0)^1*cubicMinor_045_1 a := by
  simp [cubicMinor_045_poly,cubicMinor_045_0,cubicMinor_045_1] ; ring

def cubicMinor_123_0 (a : Fin 10→R) : R :=
  (-1)*a 3*a 4^2 +
  (4)*a 3^2*a 5 +
  (6)*a 2*a 4*a 6 +
  (-4)*a 2*a 3*a 7 +
  (-12)*a 1*a 5*a 6 +
  (2)*a 1*a 4*a 7

theorem cubicMinor_123_decomp (a : Fin 10→R) : cubicMinor_123_poly a = (a 0)^0*cubicMinor_123_0 a := by
  simp [cubicMinor_123_poly,cubicMinor_123_0]

def cubicMinor_124_0 (a : Fin 10→R) : R :=
  (-1)*a 4^3 +
  (4)*a 3*a 4*a 5 +
  (4)*a 2*a 4*a 7 +
  (-8)*a 2*a 3*a 8 +
  (-8)*a 1*a 5*a 7 +
  (4)*a 1*a 4*a 8

theorem cubicMinor_124_decomp (a : Fin 10→R) : cubicMinor_124_poly a = (a 0)^0*cubicMinor_124_0 a := by
  simp [cubicMinor_124_poly,cubicMinor_124_0]

def cubicMinor_125_0 (a : Fin 10→R) : R :=
  (-1)*a 4^2*a 5 +
  (4)*a 3*a 5^2 +
  (2)*a 2*a 4*a 8 +
  (-12)*a 2*a 3*a 9 +
  (-4)*a 1*a 5*a 8 +
  (6)*a 1*a 4*a 9

theorem cubicMinor_125_decomp (a : Fin 10→R) : cubicMinor_125_poly a = (a 0)^0*cubicMinor_125_0 a := by
  simp [cubicMinor_125_poly,cubicMinor_125_0]

def cubicMinor_134_0 (a : Fin 10→R) : R :=
  (-3)*a 4^2*a 6 +
  (4)*a 3*a 4*a 7 +
  (-4)*a 3^2*a 8 +
  (-4)*a 1*a 7^2 +
  (12)*a 1*a 6*a 8

theorem cubicMinor_134_decomp (a : Fin 10→R) : cubicMinor_134_poly a = (a 0)^0*cubicMinor_134_0 a := by
  simp [cubicMinor_134_poly,cubicMinor_134_0]

def cubicMinor_135_0 (a : Fin 10→R) : R :=
  (-3)*a 4*a 5*a 6 +
  (2)*a 3*a 5*a 7 +
  (1)*a 3*a 4*a 8 +
  (-6)*a 3^2*a 9 +
  (-2)*a 1*a 7*a 8 +
  (18)*a 1*a 6*a 9

theorem cubicMinor_135_decomp (a : Fin 10→R) : cubicMinor_135_poly a = (a 0)^0*cubicMinor_135_0 a := by
  simp [cubicMinor_135_poly,cubicMinor_135_0]

def cubicMinor_145_0 (a : Fin 10→R) : R :=
  (-2)*a 4*a 5*a 7 +
  (1)*a 4^2*a 8 +
  (4)*a 3*a 5*a 8 +
  (-6)*a 3*a 4*a 9 +
  (-4)*a 1*a 8^2 +
  (12)*a 1*a 7*a 9

theorem cubicMinor_145_decomp (a : Fin 10→R) : cubicMinor_145_poly a = (a 0)^0*cubicMinor_145_0 a := by
  simp [cubicMinor_145_poly,cubicMinor_145_0]

def cubicMinor_234_0 (a : Fin 10→R) : R :=
  (-6)*a 4*a 5*a 6 +
  (1)*a 4^2*a 7 +
  (4)*a 3*a 5*a 7 +
  (-2)*a 3*a 4*a 8 +
  (-4)*a 2*a 7^2 +
  (12)*a 2*a 6*a 8

theorem cubicMinor_234_decomp (a : Fin 10→R) : cubicMinor_234_poly a = (a 0)^0*cubicMinor_234_0 a := by
  simp [cubicMinor_234_poly,cubicMinor_234_0]

def cubicMinor_235_0 (a : Fin 10→R) : R :=
  (-6)*a 5^2*a 6 +
  (1)*a 4*a 5*a 7 +
  (2)*a 3*a 5*a 8 +
  (-3)*a 3*a 4*a 9 +
  (-2)*a 2*a 7*a 8 +
  (18)*a 2*a 6*a 9

theorem cubicMinor_235_decomp (a : Fin 10→R) : cubicMinor_235_poly a = (a 0)^0*cubicMinor_235_0 a := by
  simp [cubicMinor_235_poly,cubicMinor_235_0]

def cubicMinor_245_0 (a : Fin 10→R) : R :=
  (-4)*a 5^2*a 7 +
  (4)*a 4*a 5*a 8 +
  (-3)*a 4^2*a 9 +
  (-4)*a 2*a 8^2 +
  (12)*a 2*a 7*a 9

theorem cubicMinor_245_decomp (a : Fin 10→R) : cubicMinor_245_poly a = (a 0)^0*cubicMinor_245_0 a := by
  simp [cubicMinor_245_poly,cubicMinor_245_0]

def cubicMinor_345_0 (a : Fin 10→R) : R :=
  (-2)*a 5*a 7^2 +
  (6)*a 5*a 6*a 8 +
  (1)*a 4*a 7*a 8 +
  (-9)*a 4*a 6*a 9 +
  (-2)*a 3*a 8^2 +
  (6)*a 3*a 7*a 9

theorem cubicMinor_345_decomp (a : Fin 10→R) : cubicMinor_345_poly a = (a 0)^0*cubicMinor_345_0 a := by
  simp [cubicMinor_345_poly,cubicMinor_345_0]

def cubicFourthRow_0_0 (a : Fin 10→R) : R :=
  (-24)*a 2^2*a 3 +
  (24)*a 1*a 2*a 4 +
  (-24)*a 1^2*a 5

def cubicFourthRow_0_1 (a : Fin 10→R) : R :=
  (-18)*a 4^2 +
  (72)*a 3*a 5

theorem cubicFourthRow_0_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 3 0 = (a 0)^0*cubicFourthRow_0_0 a + (a 0)^1*cubicFourthRow_0_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicFourthRow_0_0,cubicFourthRow_0_1] ; ring

def cubicFourthRow_1_0 (a : Fin 10→R) : R :=
  (-48)*a 2^2*a 6 +
  (4)*a 1*a 4^2 +
  (-16)*a 1*a 3*a 5 +
  (32)*a 1*a 2*a 7 +
  (-16)*a 1^2*a 8

def cubicFourthRow_1_1 (a : Fin 10→R) : R :=
  (144)*a 5*a 6 +
  (-48)*a 4*a 7 +
  (48)*a 3*a 8

theorem cubicFourthRow_1_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 3 1 = (a 0)^0*cubicFourthRow_1_0 a + (a 0)^1*cubicFourthRow_1_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicFourthRow_1_0,cubicFourthRow_1_1] ; ring

def cubicFourthRow_2_0 (a : Fin 10→R) : R :=
  (4)*a 2*a 4^2 +
  (-16)*a 2*a 3*a 5 +
  (-16)*a 2^2*a 7 +
  (32)*a 1*a 2*a 8 +
  (-48)*a 1^2*a 9

def cubicFourthRow_2_1 (a : Fin 10→R) : R :=
  (48)*a 5*a 7 +
  (-48)*a 4*a 8 +
  (144)*a 3*a 9

theorem cubicFourthRow_2_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 3 2 = (a 0)^0*cubicFourthRow_2_0 a + (a 0)^1*cubicFourthRow_2_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicFourthRow_2_0,cubicFourthRow_2_1] ; ring

def cubicFourthRow_3_0 (a : Fin 10→R) : R :=
  (2)*a 3*a 4^2 +
  (-8)*a 3^2*a 5 +
  (-24)*a 2*a 4*a 6 +
  (16)*a 2*a 3*a 7 +
  (24)*a 1*a 5*a 6 +
  (-8)*a 1*a 3*a 8

def cubicFourthRow_3_1 (a : Fin 10→R) : R :=
  (-24)*a 7^2 +
  (72)*a 6*a 8

theorem cubicFourthRow_3_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 3 3 = (a 0)^0*cubicFourthRow_3_0 a + (a 0)^1*cubicFourthRow_3_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicFourthRow_3_0,cubicFourthRow_3_1] ; ring

def cubicFourthRow_4_0 (a : Fin 10→R) : R :=
  (2)*a 4^3 +
  (-8)*a 3*a 4*a 5 +
  (-24)*a 2*a 5*a 6 +
  (-8)*a 2*a 4*a 7 +
  (24)*a 2*a 3*a 8 +
  (24)*a 1*a 5*a 7 +
  (-8)*a 1*a 4*a 8 +
  (-24)*a 1*a 3*a 9

def cubicFourthRow_4_1 (a : Fin 10→R) : R :=
  (-24)*a 7*a 8 +
  (216)*a 6*a 9

theorem cubicFourthRow_4_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 3 4 = (a 0)^0*cubicFourthRow_4_0 a + (a 0)^1*cubicFourthRow_4_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicFourthRow_4_0,cubicFourthRow_4_1] ; ring

def cubicFourthRow_5_0 (a : Fin 10→R) : R :=
  (2)*a 4^2*a 5 +
  (-8)*a 3*a 5^2 +
  (-8)*a 2*a 5*a 7 +
  (24)*a 2*a 3*a 9 +
  (16)*a 1*a 5*a 8 +
  (-24)*a 1*a 4*a 9

def cubicFourthRow_5_1 (a : Fin 10→R) : R :=
  (-24)*a 8^2 +
  (72)*a 7*a 9

theorem cubicFourthRow_5_decomp (a : Fin 10→R) : ternaryCubicDiscriminantMatrix a 3 5 = (a 0)^0*cubicFourthRow_5_0 a + (a 0)^1*cubicFourthRow_5_1 a := by
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicFourthRow_5_0,cubicFourthRow_5_1] ; ring

end SelmerRank
