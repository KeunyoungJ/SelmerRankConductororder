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

def cubicMinor_0123 (a : Fin 10→R) : Matrix (Fin 4) (Fin 4) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2,3] ![0,1,2,3]

def cubicMinor_0123_poly (a : Fin 10→R) : R :=
  (-24)*a 2^2*a 3^2*a 4^2 +
  (96)*a 2^2*a 3^3*a 5 +
  (288)*a 2^3*a 3*a 4*a 6 +
  (-192)*a 2^3*a 3^2*a 7 +
  (-288)*a 2^4*a 6^2 +
  (24)*a 1*a 2*a 3*a 4^3 +
  (-96)*a 1*a 2*a 3^2*a 4*a 5 +
  (-240)*a 1*a 2^2*a 4^2*a 6 +
  (-480)*a 1*a 2^2*a 3*a 5*a 6 +
  (192)*a 1*a 2^2*a 3*a 4*a 7 +
  (96)*a 1*a 2^2*a 3^2*a 8 +
  (384)*a 1*a 2^3*a 6*a 7 +
  (-24)*a 1^2*a 3*a 4^2*a 5 +
  (96)*a 1^2*a 3^2*a 5^2 +
  (624)*a 1^2*a 2*a 4*a 5*a 6 +
  (-48)*a 1^2*a 2*a 4^2*a 7 +
  (-96)*a 1^2*a 2*a 3*a 5*a 7 +
  (-48)*a 1^2*a 2*a 3*a 4*a 8 +
  (-96)*a 1^2*a 2*a 3^2*a 9 +
  (-96)*a 1^2*a 2^2*a 7^2 +
  (-288)*a 1^2*a 2^2*a 6*a 8 +
  (-384)*a 1^3*a 5^2*a 6 +
  (48)*a 1^3*a 4*a 5*a 7 +
  (48)*a 1^3*a 3*a 4*a 9 +
  (96)*a 1^3*a 2*a 7*a 8 +
  (288)*a 1^3*a 2*a 6*a 9 +
  (-96)*a 1^4*a 7*a 9 +
  (-24)*a 0*a 3*a 4^4 +
  (192)*a 0*a 3^2*a 4^2*a 5 +
  (-384)*a 0*a 3^3*a 5^2 +
  (216)*a 0*a 2*a 4^3*a 6 +
  (-1008)*a 0*a 2*a 3*a 4*a 5*a 6 +
  (-96)*a 0*a 2*a 3*a 4^2*a 7 +
  (672)*a 0*a 2*a 3^2*a 5*a 7 +
  (-144)*a 0*a 2*a 3^2*a 4*a 8 +
  (288)*a 0*a 2*a 3^3*a 9 +
  (1728)*a 0*a 2^2*a 5*a 6^2 +
  (-576)*a 0*a 2^2*a 4*a 6*a 7 +
  (192)*a 0*a 2^2*a 3*a 7^2 +
  (-360)*a 0*a 1*a 4^2*a 5*a 6 +
  (48)*a 0*a 1*a 4^3*a 7 +
  (1728)*a 0*a 1*a 3*a 5^2*a 6 +
  (-336)*a 0*a 1*a 3*a 4*a 5*a 7 +
  (72)*a 0*a 1*a 3*a 4^2*a 8 +
  (-144)*a 0*a 1*a 3^2*a 4*a 9 +
  (-1152)*a 0*a 1*a 2*a 5*a 6*a 7 +
  (96)*a 0*a 1*a 2*a 4*a 7^2 +
  (864)*a 0*a 1*a 2*a 4*a 6*a 8 +
  (-288)*a 0*a 1*a 2*a 3*a 7*a 8 +
  (-864)*a 0*a 1*a 2*a 3*a 6*a 9 +
  (192)*a 0*a 1^2*a 5*a 7^2 +
  (-144)*a 0*a 1^2*a 4*a 7*a 8 +
  (-432)*a 0*a 1^2*a 4*a 6*a 9 +
  (576)*a 0*a 1^2*a 3*a 7*a 9 +
  (-2592)*a 0^2*a 5^2*a 6^2 +
  (1728)*a 0^2*a 4*a 5*a 6*a 7 +
  (-72)*a 0^2*a 4^2*a 7^2 +
  (-648)*a 0^2*a 4^2*a 6*a 8 +
  (-576)*a 0^2*a 3*a 5*a 7^2 +
  (432)*a 0^2*a 3*a 4*a 7*a 8 +
  (1296)*a 0^2*a 3*a 4*a 6*a 9 +
  (-864)*a 0^2*a 3^2*a 7*a 9

def cubicMinor_0123_0 (a : Fin 10→R) : R :=
  (-24)*a 2^2*a 3^2*a 4^2 +
  (96)*a 2^2*a 3^3*a 5 +
  (288)*a 2^3*a 3*a 4*a 6 +
  (-192)*a 2^3*a 3^2*a 7 +
  (-288)*a 2^4*a 6^2 +
  (24)*a 1*a 2*a 3*a 4^3 +
  (-96)*a 1*a 2*a 3^2*a 4*a 5 +
  (-240)*a 1*a 2^2*a 4^2*a 6 +
  (-480)*a 1*a 2^2*a 3*a 5*a 6 +
  (192)*a 1*a 2^2*a 3*a 4*a 7 +
  (96)*a 1*a 2^2*a 3^2*a 8 +
  (384)*a 1*a 2^3*a 6*a 7 +
  (-24)*a 1^2*a 3*a 4^2*a 5 +
  (96)*a 1^2*a 3^2*a 5^2 +
  (624)*a 1^2*a 2*a 4*a 5*a 6 +
  (-48)*a 1^2*a 2*a 4^2*a 7 +
  (-96)*a 1^2*a 2*a 3*a 5*a 7 +
  (-48)*a 1^2*a 2*a 3*a 4*a 8 +
  (-96)*a 1^2*a 2*a 3^2*a 9 +
  (-96)*a 1^2*a 2^2*a 7^2 +
  (-288)*a 1^2*a 2^2*a 6*a 8 +
  (-384)*a 1^3*a 5^2*a 6 +
  (48)*a 1^3*a 4*a 5*a 7 +
  (48)*a 1^3*a 3*a 4*a 9 +
  (96)*a 1^3*a 2*a 7*a 8 +
  (288)*a 1^3*a 2*a 6*a 9 +
  (-96)*a 1^4*a 7*a 9

def cubicMinor_0123_1 (a : Fin 10→R) : R :=
  (-24)*a 3*a 4^4 +
  (192)*a 3^2*a 4^2*a 5 +
  (-384)*a 3^3*a 5^2 +
  (216)*a 2*a 4^3*a 6 +
  (-1008)*a 2*a 3*a 4*a 5*a 6 +
  (-96)*a 2*a 3*a 4^2*a 7 +
  (672)*a 2*a 3^2*a 5*a 7 +
  (-144)*a 2*a 3^2*a 4*a 8 +
  (288)*a 2*a 3^3*a 9 +
  (1728)*a 2^2*a 5*a 6^2 +
  (-576)*a 2^2*a 4*a 6*a 7 +
  (192)*a 2^2*a 3*a 7^2 +
  (-360)*a 1*a 4^2*a 5*a 6 +
  (48)*a 1*a 4^3*a 7 +
  (1728)*a 1*a 3*a 5^2*a 6 +
  (-336)*a 1*a 3*a 4*a 5*a 7 +
  (72)*a 1*a 3*a 4^2*a 8 +
  (-144)*a 1*a 3^2*a 4*a 9 +
  (-1152)*a 1*a 2*a 5*a 6*a 7 +
  (96)*a 1*a 2*a 4*a 7^2 +
  (864)*a 1*a 2*a 4*a 6*a 8 +
  (-288)*a 1*a 2*a 3*a 7*a 8 +
  (-864)*a 1*a 2*a 3*a 6*a 9 +
  (192)*a 1^2*a 5*a 7^2 +
  (-144)*a 1^2*a 4*a 7*a 8 +
  (-432)*a 1^2*a 4*a 6*a 9 +
  (576)*a 1^2*a 3*a 7*a 9

def cubicMinor_0123_2 (a : Fin 10→R) : R :=
  (-2592)*a 5^2*a 6^2 +
  (1728)*a 4*a 5*a 6*a 7 +
  (-72)*a 4^2*a 7^2 +
  (-648)*a 4^2*a 6*a 8 +
  (-576)*a 3*a 5*a 7^2 +
  (432)*a 3*a 4*a 7*a 8 +
  (1296)*a 3*a 4*a 6*a 9 +
  (-864)*a 3^2*a 7*a 9

theorem cubicMinor_0123_decomp (a : Fin 10→R) : cubicMinor_0123_poly a = (a 0)^0*cubicMinor_0123_0 a + (a 0)^1*cubicMinor_0123_1 a + (a 0)^2*cubicMinor_0123_2 a := by
  simp [cubicMinor_0123_poly,cubicMinor_0123_0,cubicMinor_0123_1,cubicMinor_0123_2] ; ring

theorem cubicMinor_0123_coeff_0 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_0_0 a)*(cubicMinor_123_0 a) + (1:R)*(cubicFourthRow_1_0 a)*(cubicMinor_023_0 a) + (-1:R)*(cubicFourthRow_2_0 a)*(cubicMinor_013_0 a) + (1:R)*(cubicFourthRow_3_0 a)*(cubicMinor_012_0 a) + (-1:R)*(cubicMinor_0123_0 a) = 0 := by
  unfold cubicFourthRow_0_0 cubicFourthRow_1_0 cubicFourthRow_2_0 cubicFourthRow_3_0 cubicMinor_0123_0 cubicMinor_012_0 cubicMinor_013_0 cubicMinor_023_0 cubicMinor_123_0
  ring

theorem cubicMinor_0123_coeff_1 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_0_1 a)*(cubicMinor_123_0 a) + (1:R)*(cubicFourthRow_1_0 a)*(cubicMinor_023_1 a) + (1:R)*(cubicFourthRow_1_1 a)*(cubicMinor_023_0 a) + (-1:R)*(cubicFourthRow_2_0 a)*(cubicMinor_013_1 a) + (-1:R)*(cubicFourthRow_2_1 a)*(cubicMinor_013_0 a) + (1:R)*(cubicFourthRow_3_0 a)*(cubicMinor_012_1 a) + (1:R)*(cubicFourthRow_3_1 a)*(cubicMinor_012_0 a) + (-1:R)*(cubicMinor_0123_1 a) = 0 := by
  unfold cubicFourthRow_0_1 cubicFourthRow_1_0 cubicFourthRow_1_1 cubicFourthRow_2_0 cubicFourthRow_2_1 cubicFourthRow_3_0 cubicFourthRow_3_1 cubicMinor_0123_1 cubicMinor_012_0 cubicMinor_012_1 cubicMinor_013_0 cubicMinor_013_1 cubicMinor_023_0 cubicMinor_023_1 cubicMinor_123_0
  ring

theorem cubicMinor_0123_coeff_2 (a : Fin 10→R) :
  (1:R)*(cubicFourthRow_1_1 a)*(cubicMinor_023_1 a) + (-1:R)*(cubicFourthRow_2_1 a)*(cubicMinor_013_1 a) + (1:R)*(cubicFourthRow_3_1 a)*(cubicMinor_012_1 a) + (-1:R)*(cubicMinor_0123_2 a) = 0 := by
  unfold cubicFourthRow_1_1 cubicFourthRow_2_1 cubicFourthRow_3_1 cubicMinor_0123_2 cubicMinor_012_1 cubicMinor_013_1 cubicMinor_023_1
  ring

theorem cubicMinor_0123_det (a : Fin 10→R) : (cubicMinor_0123 a).det = cubicMinor_0123_poly a := by
  rw [Matrix.det_succ_row (cubicMinor_0123 a) (Fin.last 3)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (-1:R)^3 * ternaryCubicDiscriminantMatrix a 3 0 * (cubicMinor_123 a).det + ((-1:R)^4 * ternaryCubicDiscriminantMatrix a 3 1 * (cubicMinor_023 a).det + ((-1:R)^5 * ternaryCubicDiscriminantMatrix a 3 2 * (cubicMinor_013 a).det + ((-1:R)^6 * ternaryCubicDiscriminantMatrix a 3 3 * (cubicMinor_012 a).det + 0))) = cubicMinor_0123_poly a
  rw [cubicMinor_123_det,cubicMinor_023_det,cubicMinor_013_det,cubicMinor_012_det]
  rw [cubicMinor_123_decomp,cubicMinor_023_decomp,cubicMinor_013_decomp,cubicMinor_012_decomp,cubicFourthRow_0_decomp,cubicFourthRow_1_decomp,cubicFourthRow_2_decomp,cubicFourthRow_3_decomp,cubicMinor_0123_decomp]
  have hcoeff0 := cubicMinor_0123_coeff_0 a
  have hcoeff1 := cubicMinor_0123_coeff_1 a
  have hcoeff2 := cubicMinor_0123_coeff_2 a
  generalize cubicFourthRow_0_0 a = z0, cubicFourthRow_0_1 a = z1, cubicFourthRow_1_0 a = z2, cubicFourthRow_1_1 a = z3, cubicFourthRow_2_0 a = z4, cubicFourthRow_2_1 a = z5, cubicFourthRow_3_0 a = z6, cubicFourthRow_3_1 a = z7, cubicMinor_0123_0 a = z8, cubicMinor_0123_1 a = z9, cubicMinor_0123_2 a = z10, cubicMinor_012_0 a = z11, cubicMinor_012_1 a = z12, cubicMinor_013_0 a = z13, cubicMinor_013_1 a = z14, cubicMinor_023_0 a = z15, cubicMinor_023_1 a = z16, cubicMinor_123_0 a = z17 at hcoeff0 hcoeff1 hcoeff2 ⊢
  linear_combination (a 0)^0 * hcoeff0 + (a 0)^1 * hcoeff1 + (a 0)^2 * hcoeff2

end SelmerRank
