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

def cubicMinor_0135 (a : Fin 10→R) : Matrix (Fin 4) (Fin 4) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2,3] ![0,1,3,5]

def cubicMinor_0135_poly (a : Fin 10→R) : R :=
  (-120)*a 2^2*a 3*a 4*a 5*a 6 +
  (96)*a 2^2*a 3^2*a 5*a 7 +
  (24)*a 2^2*a 3^2*a 4*a 8 +
  (-192)*a 2^2*a 3^3*a 9 +
  (144)*a 2^3*a 5*a 6^2 +
  (-48)*a 2^3*a 3*a 6*a 8 +
  (96)*a 1*a 2*a 4^2*a 5*a 6 +
  (48)*a 1*a 2*a 3*a 5^2*a 6 +
  (-72)*a 1*a 2*a 3*a 4*a 5*a 7 +
  (-24)*a 1*a 2*a 3*a 4^2*a 8 +
  (-48)*a 1*a 2*a 3^2*a 5*a 8 +
  (216)*a 1*a 2*a 3^2*a 4*a 9 +
  (-192)*a 1*a 2^2*a 5*a 6*a 7 +
  (48)*a 1*a 2^2*a 4*a 6*a 8 +
  (-48)*a 1*a 2^2*a 3*a 7*a 8 +
  (720)*a 1*a 2^2*a 3*a 6*a 9 +
  (-96)*a 1^2*a 4*a 5^2*a 6 +
  (48)*a 1^2*a 3*a 5^2*a 7 +
  (48)*a 1^2*a 3*a 4*a 5*a 8 +
  (-24)*a 1^2*a 3*a 4^2*a 9 +
  (-144)*a 1^2*a 3^2*a 5*a 9 +
  (48)*a 1^2*a 2*a 5*a 7^2 +
  (96)*a 1^2*a 2*a 5*a 6*a 8 +
  (48)*a 1^2*a 2*a 4*a 7*a 8 +
  (-720)*a 1^2*a 2*a 4*a 6*a 9 +
  (-48)*a 1^2*a 2*a 3*a 7*a 9 +
  (-96)*a 1^3*a 5*a 7*a 8 +
  (576)*a 1^3*a 5*a 6*a 9 +
  (48)*a 1^3*a 4*a 7*a 9 +
  (-72)*a 0*a 4^3*a 5*a 6 +
  (288)*a 0*a 3*a 4*a 5^2*a 6 +
  (48)*a 0*a 3*a 4^2*a 5*a 7 +
  (24)*a 0*a 3*a 4^3*a 8 +
  (-192)*a 0*a 3^2*a 5^2*a 7 +
  (-96)*a 0*a 3^2*a 4*a 5*a 8 +
  (-144)*a 0*a 3^2*a 4^2*a 9 +
  (576)*a 0*a 3^3*a 5*a 9 +
  (-432)*a 0*a 2*a 5^2*a 6^2 +
  (216)*a 0*a 2*a 4*a 5*a 6*a 7 +
  (-72)*a 0*a 2*a 4^2*a 6*a 8 +
  (-96)*a 0*a 2*a 3*a 5*a 7^2 +
  (144)*a 0*a 2*a 3*a 5*a 6*a 8 +
  (216)*a 0*a 2*a 3*a 4*a 6*a 9 +
  (96)*a 0*a 2*a 3^2*a 8^2 +
  (-288)*a 0*a 2*a 3^2*a 7*a 9 +
  (144)*a 0*a 2^2*a 6*a 7*a 8 +
  (-1296)*a 0*a 2^2*a 6^2*a 9 +
  (144)*a 0*a 1*a 5^2*a 6*a 7 +
  (-24)*a 0*a 1*a 4*a 5*a 7^2 +
  (-144)*a 0*a 1*a 4*a 5*a 6*a 8 +
  (-48)*a 0*a 1*a 4^2*a 7*a 8 +
  (648)*a 0*a 1*a 4^2*a 6*a 9 +
  (336)*a 0*a 1*a 3*a 5*a 7*a 8 +
  (-2592)*a 0*a 1*a 3*a 5*a 6*a 9 +
  (-48)*a 0*a 1*a 3*a 4*a 8^2 +
  (72)*a 0*a 1*a 3*a 4*a 7*a 9 +
  (-48)*a 0*a 1*a 2*a 7^2*a 8 +
  (-288)*a 0*a 1*a 2*a 6*a 8^2 +
  (1296)*a 0*a 1*a 2*a 6*a 7*a 9 +
  (96)*a 0*a 1^2*a 7*a 8^2 +
  (-288)*a 0*a 1^2*a 7^2*a 9 +
  (-432)*a 0^2*a 5*a 6*a 7*a 8 +
  (3888)*a 0^2*a 5*a 6^2*a 9 +
  (72)*a 0^2*a 4*a 7^2*a 8 +
  (432)*a 0^2*a 4*a 6*a 8^2 +
  (-1944)*a 0^2*a 4*a 6*a 7*a 9 +
  (-288)*a 0^2*a 3*a 7*a 8^2 +
  (864)*a 0^2*a 3*a 7^2*a 9

def cubicMinor_0135_0 (a : Fin 10→R) : R :=
  (-120)*a 2^2*a 3*a 4*a 5*a 6 +
  (96)*a 2^2*a 3^2*a 5*a 7 +
  (24)*a 2^2*a 3^2*a 4*a 8 +
  (-192)*a 2^2*a 3^3*a 9 +
  (144)*a 2^3*a 5*a 6^2 +
  (-48)*a 2^3*a 3*a 6*a 8 +
  (96)*a 1*a 2*a 4^2*a 5*a 6 +
  (48)*a 1*a 2*a 3*a 5^2*a 6 +
  (-72)*a 1*a 2*a 3*a 4*a 5*a 7 +
  (-24)*a 1*a 2*a 3*a 4^2*a 8 +
  (-48)*a 1*a 2*a 3^2*a 5*a 8 +
  (216)*a 1*a 2*a 3^2*a 4*a 9 +
  (-192)*a 1*a 2^2*a 5*a 6*a 7 +
  (48)*a 1*a 2^2*a 4*a 6*a 8 +
  (-48)*a 1*a 2^2*a 3*a 7*a 8 +
  (720)*a 1*a 2^2*a 3*a 6*a 9 +
  (-96)*a 1^2*a 4*a 5^2*a 6 +
  (48)*a 1^2*a 3*a 5^2*a 7 +
  (48)*a 1^2*a 3*a 4*a 5*a 8 +
  (-24)*a 1^2*a 3*a 4^2*a 9 +
  (-144)*a 1^2*a 3^2*a 5*a 9 +
  (48)*a 1^2*a 2*a 5*a 7^2 +
  (96)*a 1^2*a 2*a 5*a 6*a 8 +
  (48)*a 1^2*a 2*a 4*a 7*a 8 +
  (-720)*a 1^2*a 2*a 4*a 6*a 9 +
  (-48)*a 1^2*a 2*a 3*a 7*a 9 +
  (-96)*a 1^3*a 5*a 7*a 8 +
  (576)*a 1^3*a 5*a 6*a 9 +
  (48)*a 1^3*a 4*a 7*a 9

def cubicMinor_0135_1 (a : Fin 10→R) : R :=
  (-72)*a 4^3*a 5*a 6 +
  (288)*a 3*a 4*a 5^2*a 6 +
  (48)*a 3*a 4^2*a 5*a 7 +
  (24)*a 3*a 4^3*a 8 +
  (-192)*a 3^2*a 5^2*a 7 +
  (-96)*a 3^2*a 4*a 5*a 8 +
  (-144)*a 3^2*a 4^2*a 9 +
  (576)*a 3^3*a 5*a 9 +
  (-432)*a 2*a 5^2*a 6^2 +
  (216)*a 2*a 4*a 5*a 6*a 7 +
  (-72)*a 2*a 4^2*a 6*a 8 +
  (-96)*a 2*a 3*a 5*a 7^2 +
  (144)*a 2*a 3*a 5*a 6*a 8 +
  (216)*a 2*a 3*a 4*a 6*a 9 +
  (96)*a 2*a 3^2*a 8^2 +
  (-288)*a 2*a 3^2*a 7*a 9 +
  (144)*a 2^2*a 6*a 7*a 8 +
  (-1296)*a 2^2*a 6^2*a 9 +
  (144)*a 1*a 5^2*a 6*a 7 +
  (-24)*a 1*a 4*a 5*a 7^2 +
  (-144)*a 1*a 4*a 5*a 6*a 8 +
  (-48)*a 1*a 4^2*a 7*a 8 +
  (648)*a 1*a 4^2*a 6*a 9 +
  (336)*a 1*a 3*a 5*a 7*a 8 +
  (-2592)*a 1*a 3*a 5*a 6*a 9 +
  (-48)*a 1*a 3*a 4*a 8^2 +
  (72)*a 1*a 3*a 4*a 7*a 9 +
  (-48)*a 1*a 2*a 7^2*a 8 +
  (-288)*a 1*a 2*a 6*a 8^2 +
  (1296)*a 1*a 2*a 6*a 7*a 9 +
  (96)*a 1^2*a 7*a 8^2 +
  (-288)*a 1^2*a 7^2*a 9

def cubicMinor_0135_2 (a : Fin 10→R) : R :=
  (-432)*a 5*a 6*a 7*a 8 +
  (3888)*a 5*a 6^2*a 9 +
  (72)*a 4*a 7^2*a 8 +
  (432)*a 4*a 6*a 8^2 +
  (-1944)*a 4*a 6*a 7*a 9 +
  (-288)*a 3*a 7*a 8^2 +
  (864)*a 3*a 7^2*a 9

theorem cubicMinor_0135_decomp (a : Fin 10→R) : cubicMinor_0135_poly a = (a 0)^0*cubicMinor_0135_0 a + (a 0)^1*cubicMinor_0135_1 a + (a 0)^2*cubicMinor_0135_2 a := by
  simp [cubicMinor_0135_poly,cubicMinor_0135_0,cubicMinor_0135_1,cubicMinor_0135_2] ; ring

theorem cubicMinor_0135_coeff_0 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_0_0 a)*(cubicMinor_135_0 a) + (1:R)*(cubicFourthRow_1_0 a)*(cubicMinor_035_0 a) + (-1:R)*(cubicFourthRow_3_0 a)*(cubicMinor_015_0 a) + (1:R)*(cubicFourthRow_5_0 a)*(cubicMinor_013_0 a) + (-1:R)*(cubicMinor_0135_0 a) = 0 := by
  unfold cubicFourthRow_0_0 cubicFourthRow_1_0 cubicFourthRow_3_0 cubicFourthRow_5_0 cubicMinor_0135_0 cubicMinor_013_0 cubicMinor_015_0 cubicMinor_035_0 cubicMinor_135_0
  ring

theorem cubicMinor_0135_coeff_1 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_0_1 a)*(cubicMinor_135_0 a) + (1:R)*(cubicFourthRow_1_0 a)*(cubicMinor_035_1 a) + (1:R)*(cubicFourthRow_1_1 a)*(cubicMinor_035_0 a) + (-1:R)*(cubicFourthRow_3_0 a)*(cubicMinor_015_1 a) + (-1:R)*(cubicFourthRow_3_1 a)*(cubicMinor_015_0 a) + (1:R)*(cubicFourthRow_5_0 a)*(cubicMinor_013_1 a) + (1:R)*(cubicFourthRow_5_1 a)*(cubicMinor_013_0 a) + (-1:R)*(cubicMinor_0135_1 a) = 0 := by
  unfold cubicFourthRow_0_1 cubicFourthRow_1_0 cubicFourthRow_1_1 cubicFourthRow_3_0 cubicFourthRow_3_1 cubicFourthRow_5_0 cubicFourthRow_5_1 cubicMinor_0135_1 cubicMinor_013_0 cubicMinor_013_1 cubicMinor_015_0 cubicMinor_015_1 cubicMinor_035_0 cubicMinor_035_1 cubicMinor_135_0
  ring

theorem cubicMinor_0135_coeff_2 (a : Fin 10→R) :
  (1:R)*(cubicFourthRow_1_1 a)*(cubicMinor_035_1 a) + (-1:R)*(cubicFourthRow_3_1 a)*(cubicMinor_015_1 a) + (1:R)*(cubicFourthRow_5_1 a)*(cubicMinor_013_1 a) + (-1:R)*(cubicMinor_0135_2 a) = 0 := by
  unfold cubicFourthRow_1_1 cubicFourthRow_3_1 cubicFourthRow_5_1 cubicMinor_0135_2 cubicMinor_013_1 cubicMinor_015_1 cubicMinor_035_1
  ring

theorem cubicMinor_0135_det (a : Fin 10→R) : (cubicMinor_0135 a).det = cubicMinor_0135_poly a := by
  rw [Matrix.det_succ_row (cubicMinor_0135 a) (Fin.last 3)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (-1:R)^3 * ternaryCubicDiscriminantMatrix a 3 0 * (cubicMinor_135 a).det + ((-1:R)^4 * ternaryCubicDiscriminantMatrix a 3 1 * (cubicMinor_035 a).det + ((-1:R)^5 * ternaryCubicDiscriminantMatrix a 3 3 * (cubicMinor_015 a).det + ((-1:R)^6 * ternaryCubicDiscriminantMatrix a 3 5 * (cubicMinor_013 a).det + 0))) = cubicMinor_0135_poly a
  rw [cubicMinor_135_det,cubicMinor_035_det,cubicMinor_015_det,cubicMinor_013_det]
  rw [cubicMinor_135_decomp,cubicMinor_035_decomp,cubicMinor_015_decomp,cubicMinor_013_decomp,cubicFourthRow_0_decomp,cubicFourthRow_1_decomp,cubicFourthRow_3_decomp,cubicFourthRow_5_decomp,cubicMinor_0135_decomp]
  have hcoeff0 := cubicMinor_0135_coeff_0 a
  have hcoeff1 := cubicMinor_0135_coeff_1 a
  have hcoeff2 := cubicMinor_0135_coeff_2 a
  generalize cubicFourthRow_0_0 a = z0, cubicFourthRow_0_1 a = z1, cubicFourthRow_1_0 a = z2, cubicFourthRow_1_1 a = z3, cubicFourthRow_3_0 a = z4, cubicFourthRow_3_1 a = z5, cubicFourthRow_5_0 a = z6, cubicFourthRow_5_1 a = z7, cubicMinor_0135_0 a = z8, cubicMinor_0135_1 a = z9, cubicMinor_0135_2 a = z10, cubicMinor_013_0 a = z11, cubicMinor_013_1 a = z12, cubicMinor_015_0 a = z13, cubicMinor_015_1 a = z14, cubicMinor_035_0 a = z15, cubicMinor_035_1 a = z16, cubicMinor_135_0 a = z17 at hcoeff0 hcoeff1 hcoeff2 ⊢
  linear_combination (a 0)^0 * hcoeff0 + (a 0)^1 * hcoeff1 + (a 0)^2 * hcoeff2

end SelmerRank
