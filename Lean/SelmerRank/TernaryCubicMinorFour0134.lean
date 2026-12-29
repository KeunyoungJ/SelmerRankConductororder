import SelmerRank.TernaryCubicMinorThreeCoefficients
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def cubicMinor_0134 (a : Fin 10→R) : Matrix (Fin 4) (Fin 4) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2,3] ![0,1,3,4]

def cubicMinor_0134_poly (a : Fin 10→R) : R :=
  (-120)*a 2^2*a 3*a 4^2*a 6 +
  (48)*a 2^2*a 3^2*a 5*a 6 +
  (144)*a 2^2*a 3^2*a 4*a 7 +
  (-144)*a 2^2*a 3^3*a 8 +
  (144)*a 2^3*a 4*a 6^2 +
  (-96)*a 2^3*a 3*a 6*a 7 +
  (96)*a 1*a 2*a 4^3*a 6 +
  (24)*a 1*a 2*a 3*a 4*a 5*a 6 +
  (-120)*a 1*a 2*a 3*a 4^2*a 7 +
  (-48)*a 1*a 2*a 3^2*a 5*a 7 +
  (120)*a 1*a 2*a 3^2*a 4*a 8 +
  (48)*a 1*a 2*a 3^3*a 9 +
  (-144)*a 1*a 2^2*a 5*a 6^2 +
  (-96)*a 1*a 2^2*a 4*a 6*a 7 +
  (-96)*a 1*a 2^2*a 3*a 7^2 +
  (528)*a 1*a 2^2*a 3*a 6*a 8 +
  (-96)*a 1^2*a 4^2*a 5*a 6 +
  (120)*a 1^2*a 3*a 4*a 5*a 7 +
  (-96)*a 1^2*a 3^2*a 5*a 8 +
  (-24)*a 1^2*a 3^2*a 4*a 9 +
  (96)*a 1^2*a 2*a 5*a 6*a 7 +
  (144)*a 1^2*a 2*a 4*a 7^2 +
  (-384)*a 1^2*a 2*a 4*a 6*a 8 +
  (-48)*a 1^2*a 2*a 3*a 7*a 8 +
  (-144)*a 1^2*a 2*a 3*a 6*a 9 +
  (-144)*a 1^3*a 5*a 7^2 +
  (384)*a 1^3*a 5*a 6*a 8 +
  (48)*a 1^3*a 3*a 7*a 9 +
  (-72)*a 0*a 4^4*a 6 +
  (288)*a 0*a 3*a 4^2*a 5*a 6 +
  (96)*a 0*a 3*a 4^3*a 7 +
  (-384)*a 0*a 3^2*a 4*a 5*a 7 +
  (-96)*a 0*a 3^2*a 4^2*a 8 +
  (384)*a 0*a 3^3*a 5*a 8 +
  (-216)*a 0*a 2*a 4*a 5*a 6^2 +
  (72)*a 0*a 2*a 4^2*a 6*a 7 +
  (144)*a 0*a 2*a 3*a 5*a 6*a 7 +
  (-96)*a 0*a 2*a 3*a 4*a 7^2 +
  (72)*a 0*a 2*a 3*a 4*a 6*a 8 +
  (96)*a 0*a 2*a 3^2*a 7*a 8 +
  (-432)*a 0*a 2*a 3^2*a 6*a 9 +
  (288)*a 0*a 2^2*a 6*a 7^2 +
  (-864)*a 0*a 2^2*a 6^2*a 8 +
  (72)*a 0*a 1*a 4*a 5*a 6*a 7 +
  (-120)*a 0*a 1*a 4^2*a 7^2 +
  (288)*a 0*a 1*a 4^2*a 6*a 8 +
  (528)*a 0*a 1*a 3*a 5*a 7^2 +
  (-1728)*a 0*a 1*a 3*a 5*a 6*a 8 +
  (24)*a 0*a 1*a 3*a 4*a 7*a 8 +
  (432)*a 0*a 1*a 3*a 4*a 6*a 9 +
  (-144)*a 0*a 1*a 3^2*a 7*a 9 +
  (-96)*a 0*a 1*a 2*a 7^3 +
  (144)*a 0*a 1*a 2*a 6*a 7*a 8 +
  (1296)*a 0*a 1*a 2*a 6^2*a 9 +
  (48)*a 0*a 1^2*a 7^2*a 8 +
  (-432)*a 0*a 1^2*a 6*a 7*a 9 +
  (-864)*a 0^2*a 5*a 6*a 7^2 +
  (2592)*a 0^2*a 5*a 6^2*a 8 +
  (144)*a 0^2*a 4*a 7^3 +
  (-216)*a 0^2*a 4*a 6*a 7*a 8 +
  (-1944)*a 0^2*a 4*a 6^2*a 9 +
  (-144)*a 0^2*a 3*a 7^2*a 8 +
  (1296)*a 0^2*a 3*a 6*a 7*a 9

def cubicMinor_0134_0 (a : Fin 10→R) : R :=
  (-120)*a 2^2*a 3*a 4^2*a 6 +
  (48)*a 2^2*a 3^2*a 5*a 6 +
  (144)*a 2^2*a 3^2*a 4*a 7 +
  (-144)*a 2^2*a 3^3*a 8 +
  (144)*a 2^3*a 4*a 6^2 +
  (-96)*a 2^3*a 3*a 6*a 7 +
  (96)*a 1*a 2*a 4^3*a 6 +
  (24)*a 1*a 2*a 3*a 4*a 5*a 6 +
  (-120)*a 1*a 2*a 3*a 4^2*a 7 +
  (-48)*a 1*a 2*a 3^2*a 5*a 7 +
  (120)*a 1*a 2*a 3^2*a 4*a 8 +
  (48)*a 1*a 2*a 3^3*a 9 +
  (-144)*a 1*a 2^2*a 5*a 6^2 +
  (-96)*a 1*a 2^2*a 4*a 6*a 7 +
  (-96)*a 1*a 2^2*a 3*a 7^2 +
  (528)*a 1*a 2^2*a 3*a 6*a 8 +
  (-96)*a 1^2*a 4^2*a 5*a 6 +
  (120)*a 1^2*a 3*a 4*a 5*a 7 +
  (-96)*a 1^2*a 3^2*a 5*a 8 +
  (-24)*a 1^2*a 3^2*a 4*a 9 +
  (96)*a 1^2*a 2*a 5*a 6*a 7 +
  (144)*a 1^2*a 2*a 4*a 7^2 +
  (-384)*a 1^2*a 2*a 4*a 6*a 8 +
  (-48)*a 1^2*a 2*a 3*a 7*a 8 +
  (-144)*a 1^2*a 2*a 3*a 6*a 9 +
  (-144)*a 1^3*a 5*a 7^2 +
  (384)*a 1^3*a 5*a 6*a 8 +
  (48)*a 1^3*a 3*a 7*a 9

def cubicMinor_0134_1 (a : Fin 10→R) : R :=
  (-72)*a 4^4*a 6 +
  (288)*a 3*a 4^2*a 5*a 6 +
  (96)*a 3*a 4^3*a 7 +
  (-384)*a 3^2*a 4*a 5*a 7 +
  (-96)*a 3^2*a 4^2*a 8 +
  (384)*a 3^3*a 5*a 8 +
  (-216)*a 2*a 4*a 5*a 6^2 +
  (72)*a 2*a 4^2*a 6*a 7 +
  (144)*a 2*a 3*a 5*a 6*a 7 +
  (-96)*a 2*a 3*a 4*a 7^2 +
  (72)*a 2*a 3*a 4*a 6*a 8 +
  (96)*a 2*a 3^2*a 7*a 8 +
  (-432)*a 2*a 3^2*a 6*a 9 +
  (288)*a 2^2*a 6*a 7^2 +
  (-864)*a 2^2*a 6^2*a 8 +
  (72)*a 1*a 4*a 5*a 6*a 7 +
  (-120)*a 1*a 4^2*a 7^2 +
  (288)*a 1*a 4^2*a 6*a 8 +
  (528)*a 1*a 3*a 5*a 7^2 +
  (-1728)*a 1*a 3*a 5*a 6*a 8 +
  (24)*a 1*a 3*a 4*a 7*a 8 +
  (432)*a 1*a 3*a 4*a 6*a 9 +
  (-144)*a 1*a 3^2*a 7*a 9 +
  (-96)*a 1*a 2*a 7^3 +
  (144)*a 1*a 2*a 6*a 7*a 8 +
  (1296)*a 1*a 2*a 6^2*a 9 +
  (48)*a 1^2*a 7^2*a 8 +
  (-432)*a 1^2*a 6*a 7*a 9

def cubicMinor_0134_2 (a : Fin 10→R) : R :=
  (-864)*a 5*a 6*a 7^2 +
  (2592)*a 5*a 6^2*a 8 +
  (144)*a 4*a 7^3 +
  (-216)*a 4*a 6*a 7*a 8 +
  (-1944)*a 4*a 6^2*a 9 +
  (-144)*a 3*a 7^2*a 8 +
  (1296)*a 3*a 6*a 7*a 9

theorem cubicMinor_0134_decomp (a : Fin 10→R) : cubicMinor_0134_poly a = (a 0)^0*cubicMinor_0134_0 a + (a 0)^1*cubicMinor_0134_1 a + (a 0)^2*cubicMinor_0134_2 a := by
  simp [cubicMinor_0134_poly,cubicMinor_0134_0,cubicMinor_0134_1,cubicMinor_0134_2] ; ring

theorem cubicMinor_0134_coeff_0 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_0_0 a)*(cubicMinor_134_0 a) + (1:R)*(cubicFourthRow_1_0 a)*(cubicMinor_034_0 a) + (-1:R)*(cubicFourthRow_3_0 a)*(cubicMinor_014_0 a) + (1:R)*(cubicFourthRow_4_0 a)*(cubicMinor_013_0 a) + (-1:R)*(cubicMinor_0134_0 a) = 0 := by
  unfold cubicFourthRow_0_0 cubicFourthRow_1_0 cubicFourthRow_3_0 cubicFourthRow_4_0 cubicMinor_0134_0 cubicMinor_013_0 cubicMinor_014_0 cubicMinor_034_0 cubicMinor_134_0
  ring

theorem cubicMinor_0134_coeff_1 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_0_1 a)*(cubicMinor_134_0 a) + (1:R)*(cubicFourthRow_1_0 a)*(cubicMinor_034_1 a) + (1:R)*(cubicFourthRow_1_1 a)*(cubicMinor_034_0 a) + (-1:R)*(cubicFourthRow_3_0 a)*(cubicMinor_014_1 a) + (-1:R)*(cubicFourthRow_3_1 a)*(cubicMinor_014_0 a) + (1:R)*(cubicFourthRow_4_0 a)*(cubicMinor_013_1 a) + (1:R)*(cubicFourthRow_4_1 a)*(cubicMinor_013_0 a) + (-1:R)*(cubicMinor_0134_1 a) = 0 := by
  unfold cubicFourthRow_0_1 cubicFourthRow_1_0 cubicFourthRow_1_1 cubicFourthRow_3_0 cubicFourthRow_3_1 cubicFourthRow_4_0 cubicFourthRow_4_1 cubicMinor_0134_1 cubicMinor_013_0 cubicMinor_013_1 cubicMinor_014_0 cubicMinor_014_1 cubicMinor_034_0 cubicMinor_034_1 cubicMinor_134_0
  ring

theorem cubicMinor_0134_coeff_2 (a : Fin 10→R) :
  (1:R)*(cubicFourthRow_1_1 a)*(cubicMinor_034_1 a) + (-1:R)*(cubicFourthRow_3_1 a)*(cubicMinor_014_1 a) + (1:R)*(cubicFourthRow_4_1 a)*(cubicMinor_013_1 a) + (-1:R)*(cubicMinor_0134_2 a) = 0 := by
  unfold cubicFourthRow_1_1 cubicFourthRow_3_1 cubicFourthRow_4_1 cubicMinor_0134_2 cubicMinor_013_1 cubicMinor_014_1 cubicMinor_034_1
  ring

theorem cubicMinor_0134_det (a : Fin 10→R) : (cubicMinor_0134 a).det = cubicMinor_0134_poly a := by
  rw [Matrix.det_succ_row (cubicMinor_0134 a) (Fin.last 3)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (-1:R)^3 * ternaryCubicDiscriminantMatrix a 3 0 * (cubicMinor_134 a).det + ((-1:R)^4 * ternaryCubicDiscriminantMatrix a 3 1 * (cubicMinor_034 a).det + ((-1:R)^5 * ternaryCubicDiscriminantMatrix a 3 3 * (cubicMinor_014 a).det + ((-1:R)^6 * ternaryCubicDiscriminantMatrix a 3 4 * (cubicMinor_013 a).det + 0))) = cubicMinor_0134_poly a
  rw [cubicMinor_134_det,cubicMinor_034_det,cubicMinor_014_det,cubicMinor_013_det]
  rw [cubicMinor_134_decomp,cubicMinor_034_decomp,cubicMinor_014_decomp,cubicMinor_013_decomp,cubicFourthRow_0_decomp,cubicFourthRow_1_decomp,cubicFourthRow_3_decomp,cubicFourthRow_4_decomp,cubicMinor_0134_decomp]
  have hcoeff0 := cubicMinor_0134_coeff_0 a
  have hcoeff1 := cubicMinor_0134_coeff_1 a
  have hcoeff2 := cubicMinor_0134_coeff_2 a
  generalize cubicFourthRow_0_0 a = z0, cubicFourthRow_0_1 a = z1, cubicFourthRow_1_0 a = z2, cubicFourthRow_1_1 a = z3, cubicFourthRow_3_0 a = z4, cubicFourthRow_3_1 a = z5, cubicFourthRow_4_0 a = z6, cubicFourthRow_4_1 a = z7, cubicMinor_0134_0 a = z8, cubicMinor_0134_1 a = z9, cubicMinor_0134_2 a = z10, cubicMinor_013_0 a = z11, cubicMinor_013_1 a = z12, cubicMinor_014_0 a = z13, cubicMinor_014_1 a = z14, cubicMinor_034_0 a = z15, cubicMinor_034_1 a = z16, cubicMinor_134_0 a = z17 at hcoeff0 hcoeff1 hcoeff2 ⊢
  linear_combination (a 0)^0 * hcoeff0 + (a 0)^1 * hcoeff1 + (a 0)^2 * hcoeff2

end SelmerRank
