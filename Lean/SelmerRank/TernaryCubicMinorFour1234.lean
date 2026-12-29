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

def cubicMinor_1234 (a : Fin 10→R) : Matrix (Fin 4) (Fin 4) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2,3] ![1,2,3,4]

def cubicMinor_1234_poly (a : Fin 10→R) : R :=
  (-24)*a 2*a 4^4*a 6 +
  (120)*a 2*a 3*a 4^2*a 5*a 6 +
  (24)*a 2*a 3*a 4^3*a 7 +
  (-96)*a 2*a 3^2*a 5^2*a 6 +
  (-96)*a 2*a 3^2*a 4*a 5*a 7 +
  (-24)*a 2*a 3^2*a 4^2*a 8 +
  (96)*a 2*a 3^3*a 5*a 8 +
  (-432)*a 2^2*a 4*a 5*a 6^2 +
  (144)*a 2^2*a 4^2*a 6*a 7 +
  (288)*a 2^2*a 3*a 5*a 6*a 7 +
  (-96)*a 2^2*a 3*a 4*a 7^2 +
  (-144)*a 2^2*a 3*a 4*a 6*a 8 +
  (96)*a 2^2*a 3^2*a 7*a 8 +
  (-192)*a 2^3*a 6*a 7^2 +
  (576)*a 2^3*a 6^2*a 8 +
  (24)*a 1*a 4^3*a 5*a 6 +
  (-96)*a 1*a 3*a 4*a 5^2*a 6 +
  (-24)*a 1*a 3*a 4^2*a 5*a 7 +
  (96)*a 1*a 3^2*a 5^2*a 7 +
  (24)*a 1*a 3^2*a 4^2*a 9 +
  (-96)*a 1*a 3^3*a 5*a 9 +
  (288)*a 1*a 2*a 5^2*a 6^2 +
  (96)*a 1*a 2*a 4*a 5*a 6*a 7 +
  (-48)*a 1*a 2*a 4^2*a 7^2 +
  (-48)*a 1*a 2*a 4^2*a 6*a 8 +
  (-96)*a 1*a 2*a 3*a 5*a 7^2 +
  (-96)*a 1*a 2*a 3*a 5*a 6*a 8 +
  (240)*a 1*a 2*a 3*a 4*a 7*a 8 +
  (-144)*a 1*a 2*a 3*a 4*a 6*a 9 +
  (-192)*a 1*a 2*a 3^2*a 8^2 +
  (96)*a 1*a 2*a 3^2*a 7*a 9 +
  (192)*a 1*a 2^2*a 7^3 +
  (-576)*a 1*a 2^2*a 6*a 7*a 8 +
  (-96)*a 1^2*a 5^2*a 6*a 7 +
  (48)*a 1^2*a 4*a 5*a 7^2 +
  (-96)*a 1^2*a 4*a 5*a 6*a 8 +
  (144)*a 1^2*a 4^2*a 6*a 9 +
  (288)*a 1^2*a 3*a 5*a 6*a 9 +
  (-240)*a 1^2*a 3*a 4*a 7*a 9 +
  (192)*a 1^2*a 3^2*a 8*a 9 +
  (-192)*a 1^2*a 2*a 7^2*a 8 +
  (576)*a 1^2*a 2*a 6*a 8^2 +
  (192)*a 1^3*a 7^2*a 9 +
  (-576)*a 1^3*a 6*a 8*a 9 +
  (864)*a 0*a 4*a 5^2*a 6^2 +
  (-576)*a 0*a 4^2*a 5*a 6*a 7 +
  (24)*a 0*a 4^3*a 7^2 +
  (216)*a 0*a 4^3*a 6*a 8 +
  (-576)*a 0*a 3*a 5^2*a 6*a 7 +
  (480)*a 0*a 3*a 4*a 5*a 7^2 +
  (288)*a 0*a 3*a 4*a 5*a 6*a 8 +
  (-312)*a 0*a 3*a 4^2*a 7*a 8 +
  (-648)*a 0*a 3*a 4^2*a 6*a 9 +
  (-480)*a 0*a 3^2*a 5*a 7*a 8 +
  (864)*a 0*a 3^2*a 5*a 6*a 9 +
  (288)*a 0*a 3^2*a 4*a 8^2 +
  (576)*a 0*a 3^2*a 4*a 7*a 9 +
  (-576)*a 0*a 3^3*a 8*a 9 +
  (576)*a 0*a 2*a 5*a 6*a 7^2 +
  (-1728)*a 0*a 2*a 5*a 6^2*a 8 +
  (-96)*a 0*a 2*a 4*a 7^3 +
  (144)*a 0*a 2*a 4*a 6*a 7*a 8 +
  (1296)*a 0*a 2*a 4*a 6^2*a 9 +
  (96)*a 0*a 2*a 3*a 7^2*a 8 +
  (-864)*a 0*a 2*a 3*a 6*a 7*a 9 +
  (-384)*a 0*a 1*a 5*a 7^3 +
  (1440)*a 0*a 1*a 5*a 6*a 7*a 8 +
  (-2592)*a 0*a 1*a 5*a 6^2*a 9 +
  (240)*a 0*a 1*a 4*a 7^2*a 8 +
  (-864)*a 0*a 1*a 4*a 6*a 8^2 +
  (432)*a 0*a 1*a 4*a 6*a 7*a 9 +
  (-576)*a 0*a 1*a 3*a 7^2*a 9 +
  (1728)*a 0*a 1*a 3*a 6*a 8*a 9

def cubicMinor_1234_0 (a : Fin 10→R) : R :=
  (-24)*a 2*a 4^4*a 6 +
  (120)*a 2*a 3*a 4^2*a 5*a 6 +
  (24)*a 2*a 3*a 4^3*a 7 +
  (-96)*a 2*a 3^2*a 5^2*a 6 +
  (-96)*a 2*a 3^2*a 4*a 5*a 7 +
  (-24)*a 2*a 3^2*a 4^2*a 8 +
  (96)*a 2*a 3^3*a 5*a 8 +
  (-432)*a 2^2*a 4*a 5*a 6^2 +
  (144)*a 2^2*a 4^2*a 6*a 7 +
  (288)*a 2^2*a 3*a 5*a 6*a 7 +
  (-96)*a 2^2*a 3*a 4*a 7^2 +
  (-144)*a 2^2*a 3*a 4*a 6*a 8 +
  (96)*a 2^2*a 3^2*a 7*a 8 +
  (-192)*a 2^3*a 6*a 7^2 +
  (576)*a 2^3*a 6^2*a 8 +
  (24)*a 1*a 4^3*a 5*a 6 +
  (-96)*a 1*a 3*a 4*a 5^2*a 6 +
  (-24)*a 1*a 3*a 4^2*a 5*a 7 +
  (96)*a 1*a 3^2*a 5^2*a 7 +
  (24)*a 1*a 3^2*a 4^2*a 9 +
  (-96)*a 1*a 3^3*a 5*a 9 +
  (288)*a 1*a 2*a 5^2*a 6^2 +
  (96)*a 1*a 2*a 4*a 5*a 6*a 7 +
  (-48)*a 1*a 2*a 4^2*a 7^2 +
  (-48)*a 1*a 2*a 4^2*a 6*a 8 +
  (-96)*a 1*a 2*a 3*a 5*a 7^2 +
  (-96)*a 1*a 2*a 3*a 5*a 6*a 8 +
  (240)*a 1*a 2*a 3*a 4*a 7*a 8 +
  (-144)*a 1*a 2*a 3*a 4*a 6*a 9 +
  (-192)*a 1*a 2*a 3^2*a 8^2 +
  (96)*a 1*a 2*a 3^2*a 7*a 9 +
  (192)*a 1*a 2^2*a 7^3 +
  (-576)*a 1*a 2^2*a 6*a 7*a 8 +
  (-96)*a 1^2*a 5^2*a 6*a 7 +
  (48)*a 1^2*a 4*a 5*a 7^2 +
  (-96)*a 1^2*a 4*a 5*a 6*a 8 +
  (144)*a 1^2*a 4^2*a 6*a 9 +
  (288)*a 1^2*a 3*a 5*a 6*a 9 +
  (-240)*a 1^2*a 3*a 4*a 7*a 9 +
  (192)*a 1^2*a 3^2*a 8*a 9 +
  (-192)*a 1^2*a 2*a 7^2*a 8 +
  (576)*a 1^2*a 2*a 6*a 8^2 +
  (192)*a 1^3*a 7^2*a 9 +
  (-576)*a 1^3*a 6*a 8*a 9

def cubicMinor_1234_1 (a : Fin 10→R) : R :=
  (864)*a 4*a 5^2*a 6^2 +
  (-576)*a 4^2*a 5*a 6*a 7 +
  (24)*a 4^3*a 7^2 +
  (216)*a 4^3*a 6*a 8 +
  (-576)*a 3*a 5^2*a 6*a 7 +
  (480)*a 3*a 4*a 5*a 7^2 +
  (288)*a 3*a 4*a 5*a 6*a 8 +
  (-312)*a 3*a 4^2*a 7*a 8 +
  (-648)*a 3*a 4^2*a 6*a 9 +
  (-480)*a 3^2*a 5*a 7*a 8 +
  (864)*a 3^2*a 5*a 6*a 9 +
  (288)*a 3^2*a 4*a 8^2 +
  (576)*a 3^2*a 4*a 7*a 9 +
  (-576)*a 3^3*a 8*a 9 +
  (576)*a 2*a 5*a 6*a 7^2 +
  (-1728)*a 2*a 5*a 6^2*a 8 +
  (-96)*a 2*a 4*a 7^3 +
  (144)*a 2*a 4*a 6*a 7*a 8 +
  (1296)*a 2*a 4*a 6^2*a 9 +
  (96)*a 2*a 3*a 7^2*a 8 +
  (-864)*a 2*a 3*a 6*a 7*a 9 +
  (-384)*a 1*a 5*a 7^3 +
  (1440)*a 1*a 5*a 6*a 7*a 8 +
  (-2592)*a 1*a 5*a 6^2*a 9 +
  (240)*a 1*a 4*a 7^2*a 8 +
  (-864)*a 1*a 4*a 6*a 8^2 +
  (432)*a 1*a 4*a 6*a 7*a 9 +
  (-576)*a 1*a 3*a 7^2*a 9 +
  (1728)*a 1*a 3*a 6*a 8*a 9

theorem cubicMinor_1234_decomp (a : Fin 10→R) : cubicMinor_1234_poly a = (a 0)^0*cubicMinor_1234_0 a + (a 0)^1*cubicMinor_1234_1 a := by
  simp [cubicMinor_1234_poly,cubicMinor_1234_0,cubicMinor_1234_1] ; ring

theorem cubicMinor_1234_coeff_0 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_1_0 a)*(cubicMinor_234_0 a) + (1:R)*(cubicFourthRow_2_0 a)*(cubicMinor_134_0 a) + (-1:R)*(cubicFourthRow_3_0 a)*(cubicMinor_124_0 a) + (1:R)*(cubicFourthRow_4_0 a)*(cubicMinor_123_0 a) + (-1:R)*(cubicMinor_1234_0 a) = 0 := by
  unfold cubicFourthRow_1_0 cubicFourthRow_2_0 cubicFourthRow_3_0 cubicFourthRow_4_0 cubicMinor_1234_0 cubicMinor_123_0 cubicMinor_124_0 cubicMinor_134_0 cubicMinor_234_0
  ring

theorem cubicMinor_1234_coeff_1 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_1_1 a)*(cubicMinor_234_0 a) + (1:R)*(cubicFourthRow_2_1 a)*(cubicMinor_134_0 a) + (-1:R)*(cubicFourthRow_3_1 a)*(cubicMinor_124_0 a) + (1:R)*(cubicFourthRow_4_1 a)*(cubicMinor_123_0 a) + (-1:R)*(cubicMinor_1234_1 a) = 0 := by
  unfold cubicFourthRow_1_1 cubicFourthRow_2_1 cubicFourthRow_3_1 cubicFourthRow_4_1 cubicMinor_1234_1 cubicMinor_123_0 cubicMinor_124_0 cubicMinor_134_0 cubicMinor_234_0
  ring

theorem cubicMinor_1234_det (a : Fin 10→R) : (cubicMinor_1234 a).det = cubicMinor_1234_poly a := by
  rw [Matrix.det_succ_row (cubicMinor_1234 a) (Fin.last 3)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (-1:R)^3 * ternaryCubicDiscriminantMatrix a 3 1 * (cubicMinor_234 a).det + ((-1:R)^4 * ternaryCubicDiscriminantMatrix a 3 2 * (cubicMinor_134 a).det + ((-1:R)^5 * ternaryCubicDiscriminantMatrix a 3 3 * (cubicMinor_124 a).det + ((-1:R)^6 * ternaryCubicDiscriminantMatrix a 3 4 * (cubicMinor_123 a).det + 0))) = cubicMinor_1234_poly a
  rw [cubicMinor_234_det,cubicMinor_134_det,cubicMinor_124_det,cubicMinor_123_det]
  rw [cubicMinor_234_decomp,cubicMinor_134_decomp,cubicMinor_124_decomp,cubicMinor_123_decomp,cubicFourthRow_1_decomp,cubicFourthRow_2_decomp,cubicFourthRow_3_decomp,cubicFourthRow_4_decomp,cubicMinor_1234_decomp]
  have hcoeff0 := cubicMinor_1234_coeff_0 a
  have hcoeff1 := cubicMinor_1234_coeff_1 a
  generalize cubicFourthRow_1_0 a = z0, cubicFourthRow_1_1 a = z1, cubicFourthRow_2_0 a = z2, cubicFourthRow_2_1 a = z3, cubicFourthRow_3_0 a = z4, cubicFourthRow_3_1 a = z5, cubicFourthRow_4_0 a = z6, cubicFourthRow_4_1 a = z7, cubicMinor_1234_0 a = z8, cubicMinor_1234_1 a = z9, cubicMinor_123_0 a = z10, cubicMinor_124_0 a = z11, cubicMinor_134_0 a = z12, cubicMinor_234_0 a = z13 at hcoeff0 hcoeff1 ⊢
  linear_combination (a 0)^0 * hcoeff0 + (a 0)^1 * hcoeff1

end SelmerRank
