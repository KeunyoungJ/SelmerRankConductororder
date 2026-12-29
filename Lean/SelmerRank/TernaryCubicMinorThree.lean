import SelmerRank.TernaryCubicInvariantCoordinates

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def cubicMinor_012 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![0,1,2]

def cubicMinor_012_poly (a : Fin 10→R) : R :=
  (-4)*a 2^2*a 3 +
  (4)*a 1*a 2*a 4 +
  (-4)*a 1^2*a 5 +
  (-3)*a 0*a 4^2 +
  (12)*a 0*a 3*a 5

theorem cubicMinor_012_det (a : Fin 10→R) : (cubicMinor_012 a).det = cubicMinor_012_poly a := by
  rw [cubicMinor_012,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_012_poly] ; ring

def cubicMinor_013 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![0,1,3]

def cubicMinor_013_poly (a : Fin 10→R) : R :=
  (-2)*a 2*a 3^2 +
  (1)*a 1*a 3*a 4 +
  (6)*a 1*a 2*a 6 +
  (-2)*a 1^2*a 7 +
  (-9)*a 0*a 4*a 6 +
  (6)*a 0*a 3*a 7

theorem cubicMinor_013_det (a : Fin 10→R) : (cubicMinor_013 a).det = cubicMinor_013_poly a := by
  rw [cubicMinor_013,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_013_poly] ; ring

def cubicMinor_014 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![0,1,4]

def cubicMinor_014_poly (a : Fin 10→R) : R :=
  (-2)*a 2*a 3*a 4 +
  (1)*a 1*a 4^2 +
  (4)*a 1*a 2*a 7 +
  (-4)*a 1^2*a 8 +
  (-6)*a 0*a 4*a 7 +
  (12)*a 0*a 3*a 8

theorem cubicMinor_014_det (a : Fin 10→R) : (cubicMinor_014 a).det = cubicMinor_014_poly a := by
  rw [cubicMinor_014,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_014_poly] ; ring

def cubicMinor_015 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![0,1,5]

def cubicMinor_015_poly (a : Fin 10→R) : R :=
  (-2)*a 2*a 3*a 5 +
  (1)*a 1*a 4*a 5 +
  (2)*a 1*a 2*a 8 +
  (-6)*a 1^2*a 9 +
  (-3)*a 0*a 4*a 8 +
  (18)*a 0*a 3*a 9

theorem cubicMinor_015_det (a : Fin 10→R) : (cubicMinor_015 a).det = cubicMinor_015_poly a := by
  rw [cubicMinor_015,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_015_poly] ; ring

def cubicMinor_023 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![0,2,3]

def cubicMinor_023_poly (a : Fin 10→R) : R :=
  (-1)*a 2*a 3*a 4 +
  (6)*a 2^2*a 6 +
  (2)*a 1*a 3*a 5 +
  (-2)*a 1*a 2*a 7 +
  (-18)*a 0*a 5*a 6 +
  (3)*a 0*a 4*a 7

theorem cubicMinor_023_det (a : Fin 10→R) : (cubicMinor_023 a).det = cubicMinor_023_poly a := by
  rw [cubicMinor_023,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_023_poly] ; ring

def cubicMinor_024 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![0,2,4]

def cubicMinor_024_poly (a : Fin 10→R) : R :=
  (-1)*a 2*a 4^2 +
  (4)*a 2^2*a 7 +
  (2)*a 1*a 4*a 5 +
  (-4)*a 1*a 2*a 8 +
  (-12)*a 0*a 5*a 7 +
  (6)*a 0*a 4*a 8

theorem cubicMinor_024_det (a : Fin 10→R) : (cubicMinor_024 a).det = cubicMinor_024_poly a := by
  rw [cubicMinor_024,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_024_poly] ; ring

def cubicMinor_025 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![0,2,5]

def cubicMinor_025_poly (a : Fin 10→R) : R :=
  (-1)*a 2*a 4*a 5 +
  (2)*a 2^2*a 8 +
  (2)*a 1*a 5^2 +
  (-6)*a 1*a 2*a 9 +
  (-6)*a 0*a 5*a 8 +
  (9)*a 0*a 4*a 9

theorem cubicMinor_025_det (a : Fin 10→R) : (cubicMinor_025 a).det = cubicMinor_025_poly a := by
  rw [cubicMinor_025,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_025_poly] ; ring

def cubicMinor_034 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![0,3,4]

def cubicMinor_034_poly (a : Fin 10→R) : R :=
  (-3)*a 2*a 4*a 6 +
  (2)*a 2*a 3*a 7 +
  (1)*a 1*a 4*a 7 +
  (-2)*a 1*a 3*a 8 +
  (-6)*a 0*a 7^2 +
  (18)*a 0*a 6*a 8

theorem cubicMinor_034_det (a : Fin 10→R) : (cubicMinor_034 a).det = cubicMinor_034_poly a := by
  rw [cubicMinor_034,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_034_poly] ; ring

def cubicMinor_035 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![0,3,5]

def cubicMinor_035_poly (a : Fin 10→R) : R :=
  (-3)*a 2*a 5*a 6 +
  (1)*a 2*a 3*a 8 +
  (1)*a 1*a 5*a 7 +
  (-3)*a 1*a 3*a 9 +
  (-3)*a 0*a 7*a 8 +
  (27)*a 0*a 6*a 9

theorem cubicMinor_035_det (a : Fin 10→R) : (cubicMinor_035 a).det = cubicMinor_035_poly a := by
  rw [cubicMinor_035,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_035_poly] ; ring

def cubicMinor_045 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![0,4,5]

def cubicMinor_045_poly (a : Fin 10→R) : R :=
  (-2)*a 2*a 5*a 7 +
  (1)*a 2*a 4*a 8 +
  (2)*a 1*a 5*a 8 +
  (-3)*a 1*a 4*a 9 +
  (-6)*a 0*a 8^2 +
  (18)*a 0*a 7*a 9

theorem cubicMinor_045_det (a : Fin 10→R) : (cubicMinor_045 a).det = cubicMinor_045_poly a := by
  rw [cubicMinor_045,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_045_poly] ; ring

def cubicMinor_123 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![1,2,3]

def cubicMinor_123_poly (a : Fin 10→R) : R :=
  (-1)*a 3*a 4^2 +
  (4)*a 3^2*a 5 +
  (6)*a 2*a 4*a 6 +
  (-4)*a 2*a 3*a 7 +
  (-12)*a 1*a 5*a 6 +
  (2)*a 1*a 4*a 7

theorem cubicMinor_123_det (a : Fin 10→R) : (cubicMinor_123 a).det = cubicMinor_123_poly a := by
  rw [cubicMinor_123,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_123_poly] ; ring

def cubicMinor_124 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![1,2,4]

def cubicMinor_124_poly (a : Fin 10→R) : R :=
  (-1)*a 4^3 +
  (4)*a 3*a 4*a 5 +
  (4)*a 2*a 4*a 7 +
  (-8)*a 2*a 3*a 8 +
  (-8)*a 1*a 5*a 7 +
  (4)*a 1*a 4*a 8

theorem cubicMinor_124_det (a : Fin 10→R) : (cubicMinor_124 a).det = cubicMinor_124_poly a := by
  rw [cubicMinor_124,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_124_poly] ; ring

def cubicMinor_125 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![1,2,5]

def cubicMinor_125_poly (a : Fin 10→R) : R :=
  (-1)*a 4^2*a 5 +
  (4)*a 3*a 5^2 +
  (2)*a 2*a 4*a 8 +
  (-12)*a 2*a 3*a 9 +
  (-4)*a 1*a 5*a 8 +
  (6)*a 1*a 4*a 9

theorem cubicMinor_125_det (a : Fin 10→R) : (cubicMinor_125 a).det = cubicMinor_125_poly a := by
  rw [cubicMinor_125,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_125_poly] ; ring

def cubicMinor_134 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![1,3,4]

def cubicMinor_134_poly (a : Fin 10→R) : R :=
  (-3)*a 4^2*a 6 +
  (4)*a 3*a 4*a 7 +
  (-4)*a 3^2*a 8 +
  (-4)*a 1*a 7^2 +
  (12)*a 1*a 6*a 8

theorem cubicMinor_134_det (a : Fin 10→R) : (cubicMinor_134 a).det = cubicMinor_134_poly a := by
  rw [cubicMinor_134,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_134_poly] ; ring

def cubicMinor_135 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![1,3,5]

def cubicMinor_135_poly (a : Fin 10→R) : R :=
  (-3)*a 4*a 5*a 6 +
  (2)*a 3*a 5*a 7 +
  (1)*a 3*a 4*a 8 +
  (-6)*a 3^2*a 9 +
  (-2)*a 1*a 7*a 8 +
  (18)*a 1*a 6*a 9

theorem cubicMinor_135_det (a : Fin 10→R) : (cubicMinor_135 a).det = cubicMinor_135_poly a := by
  rw [cubicMinor_135,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_135_poly] ; ring

def cubicMinor_145 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![1,4,5]

def cubicMinor_145_poly (a : Fin 10→R) : R :=
  (-2)*a 4*a 5*a 7 +
  (1)*a 4^2*a 8 +
  (4)*a 3*a 5*a 8 +
  (-6)*a 3*a 4*a 9 +
  (-4)*a 1*a 8^2 +
  (12)*a 1*a 7*a 9

theorem cubicMinor_145_det (a : Fin 10→R) : (cubicMinor_145 a).det = cubicMinor_145_poly a := by
  rw [cubicMinor_145,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_145_poly] ; ring

def cubicMinor_234 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![2,3,4]

def cubicMinor_234_poly (a : Fin 10→R) : R :=
  (-6)*a 4*a 5*a 6 +
  (1)*a 4^2*a 7 +
  (4)*a 3*a 5*a 7 +
  (-2)*a 3*a 4*a 8 +
  (-4)*a 2*a 7^2 +
  (12)*a 2*a 6*a 8

theorem cubicMinor_234_det (a : Fin 10→R) : (cubicMinor_234 a).det = cubicMinor_234_poly a := by
  rw [cubicMinor_234,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_234_poly] ; ring

def cubicMinor_235 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![2,3,5]

def cubicMinor_235_poly (a : Fin 10→R) : R :=
  (-6)*a 5^2*a 6 +
  (1)*a 4*a 5*a 7 +
  (2)*a 3*a 5*a 8 +
  (-3)*a 3*a 4*a 9 +
  (-2)*a 2*a 7*a 8 +
  (18)*a 2*a 6*a 9

theorem cubicMinor_235_det (a : Fin 10→R) : (cubicMinor_235 a).det = cubicMinor_235_poly a := by
  rw [cubicMinor_235,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_235_poly] ; ring

def cubicMinor_245 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![2,4,5]

def cubicMinor_245_poly (a : Fin 10→R) : R :=
  (-4)*a 5^2*a 7 +
  (4)*a 4*a 5*a 8 +
  (-3)*a 4^2*a 9 +
  (-4)*a 2*a 8^2 +
  (12)*a 2*a 7*a 9

theorem cubicMinor_245_det (a : Fin 10→R) : (cubicMinor_245 a).det = cubicMinor_245_poly a := by
  rw [cubicMinor_245,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_245_poly] ; ring

def cubicMinor_345 (a : Fin 10→R) : Matrix (Fin 3) (Fin 3) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2] ![3,4,5]

def cubicMinor_345_poly (a : Fin 10→R) : R :=
  (-2)*a 5*a 7^2 +
  (6)*a 5*a 6*a 8 +
  (1)*a 4*a 7*a 8 +
  (-9)*a 4*a 6*a 9 +
  (-2)*a 3*a 8^2 +
  (6)*a 3*a 7*a 9

theorem cubicMinor_345_det (a : Fin 10→R) : (cubicMinor_345 a).det = cubicMinor_345_poly a := by
  rw [cubicMinor_345,Matrix.det_fin_three]
  simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,cubicMinor_345_poly] ; ring

end SelmerRank
