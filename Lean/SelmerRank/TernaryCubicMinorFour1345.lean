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

def cubicMinor_1345 (a : Fin 10→R) : Matrix (Fin 4) (Fin 4) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2,3] ![1,3,4,5]

def cubicMinor_1345_poly (a : Fin 10→R) : R :=
  (-72)*a 2*a 4*a 5^2*a 6^2 +
  (48)*a 2*a 4^2*a 5*a 6*a 7 +
  (-24)*a 2*a 4^3*a 6*a 8 +
  (48)*a 2*a 3*a 5^2*a 6*a 7 +
  (-48)*a 2*a 3*a 4*a 5*a 7^2 +
  (24)*a 2*a 3*a 4^2*a 7*a 8 +
  (72)*a 2*a 3*a 4^2*a 6*a 9 +
  (48)*a 2*a 3^2*a 5*a 7*a 8 +
  (-144)*a 2*a 3^2*a 5*a 6*a 9 +
  (-24)*a 2*a 3^2*a 4*a 8^2 +
  (-48)*a 2*a 3^2*a 4*a 7*a 9 +
  (48)*a 2*a 3^3*a 8*a 9 +
  (-96)*a 2^2*a 5*a 6*a 7^2 +
  (288)*a 2^2*a 5*a 6^2*a 8 +
  (48)*a 2^2*a 4*a 6*a 7*a 8 +
  (-432)*a 2^2*a 4*a 6^2*a 9 +
  (-96)*a 2^2*a 3*a 6*a 8^2 +
  (288)*a 2^2*a 3*a 6*a 7*a 9 +
  (24)*a 1*a 4*a 5^2*a 6*a 7 +
  (-48)*a 1*a 4^2*a 5*a 6*a 8 +
  (72)*a 1*a 4^3*a 6*a 9 +
  (-48)*a 1*a 3*a 5^2*a 7^2 +
  (96)*a 1*a 3*a 5^2*a 6*a 8 +
  (72)*a 1*a 3*a 4*a 5*a 7*a 8 +
  (-216)*a 1*a 3*a 4*a 5*a 6*a 9 +
  (-96)*a 1*a 3*a 4^2*a 7*a 9 +
  (-96)*a 1*a 3^2*a 5*a 8^2 +
  (192)*a 1*a 3^2*a 5*a 7*a 9 +
  (120)*a 1*a 3^2*a 4*a 8*a 9 +
  (-144)*a 1*a 3^3*a 9^2 +
  (96)*a 1*a 2*a 5*a 7^3 +
  (-336)*a 1*a 2*a 5*a 6*a 7*a 8 +
  (432)*a 1*a 2*a 5*a 6^2*a 9 +
  (-48)*a 1*a 2*a 4*a 7^2*a 8 +
  (96)*a 1*a 2*a 4*a 6*a 8^2 +
  (144)*a 1*a 2*a 4*a 6*a 7*a 9 +
  (48)*a 1*a 2*a 3*a 7*a 8^2 +
  (-96)*a 1*a 2*a 3*a 7^2*a 9 +
  (-144)*a 1*a 2*a 3*a 6*a 8*a 9 +
  (-48)*a 1^2*a 5*a 7^2*a 8 +
  (192)*a 1^2*a 5*a 6*a 8^2 +
  (-144)*a 1^2*a 5*a 6*a 7*a 9 +
  (96)*a 1^2*a 4*a 7^2*a 9 +
  (-288)*a 1^2*a 4*a 6*a 8*a 9 +
  (-48)*a 1^2*a 3*a 7*a 8*a 9 +
  (432)*a 1^2*a 3*a 6*a 9^2 +
  (288)*a 0*a 5^2*a 6*a 7^2 +
  (-864)*a 0*a 5^2*a 6^2*a 8 +
  (-48)*a 0*a 4*a 5*a 7^3 +
  (-72)*a 0*a 4*a 5*a 6*a 7*a 8 +
  (1944)*a 0*a 4*a 5*a 6^2*a 9 +
  (24)*a 0*a 4^2*a 7^2*a 8 +
  (144)*a 0*a 4^2*a 6*a 8^2 +
  (-648)*a 0*a 4^2*a 6*a 7*a 9 +
  (48)*a 0*a 3*a 5*a 7^2*a 8 +
  (288)*a 0*a 3*a 5*a 6*a 8^2 +
  (-1296)*a 0*a 3*a 5*a 6*a 7*a 9 +
  (-216)*a 0*a 3*a 4*a 7*a 8^2 +
  (720)*a 0*a 3*a 4*a 7^2*a 9 +
  (-216)*a 0*a 3*a 4*a 6*a 8*a 9 +
  (192)*a 0*a 3^2*a 8^3 +
  (-720)*a 0*a 3^2*a 7*a 8*a 9 +
  (1296)*a 0*a 3^2*a 6*a 9^2 +
  (144)*a 0*a 1*a 7^2*a 8^2 +
  (-576)*a 0*a 1*a 7^3*a 9 +
  (-576)*a 0*a 1*a 6*a 8^3 +
  (2592)*a 0*a 1*a 6*a 7*a 8*a 9 +
  (-3888)*a 0*a 1*a 6^2*a 9^2

def cubicMinor_1345_0 (a : Fin 10→R) : R :=
  (-72)*a 2*a 4*a 5^2*a 6^2 +
  (48)*a 2*a 4^2*a 5*a 6*a 7 +
  (-24)*a 2*a 4^3*a 6*a 8 +
  (48)*a 2*a 3*a 5^2*a 6*a 7 +
  (-48)*a 2*a 3*a 4*a 5*a 7^2 +
  (24)*a 2*a 3*a 4^2*a 7*a 8 +
  (72)*a 2*a 3*a 4^2*a 6*a 9 +
  (48)*a 2*a 3^2*a 5*a 7*a 8 +
  (-144)*a 2*a 3^2*a 5*a 6*a 9 +
  (-24)*a 2*a 3^2*a 4*a 8^2 +
  (-48)*a 2*a 3^2*a 4*a 7*a 9 +
  (48)*a 2*a 3^3*a 8*a 9 +
  (-96)*a 2^2*a 5*a 6*a 7^2 +
  (288)*a 2^2*a 5*a 6^2*a 8 +
  (48)*a 2^2*a 4*a 6*a 7*a 8 +
  (-432)*a 2^2*a 4*a 6^2*a 9 +
  (-96)*a 2^2*a 3*a 6*a 8^2 +
  (288)*a 2^2*a 3*a 6*a 7*a 9 +
  (24)*a 1*a 4*a 5^2*a 6*a 7 +
  (-48)*a 1*a 4^2*a 5*a 6*a 8 +
  (72)*a 1*a 4^3*a 6*a 9 +
  (-48)*a 1*a 3*a 5^2*a 7^2 +
  (96)*a 1*a 3*a 5^2*a 6*a 8 +
  (72)*a 1*a 3*a 4*a 5*a 7*a 8 +
  (-216)*a 1*a 3*a 4*a 5*a 6*a 9 +
  (-96)*a 1*a 3*a 4^2*a 7*a 9 +
  (-96)*a 1*a 3^2*a 5*a 8^2 +
  (192)*a 1*a 3^2*a 5*a 7*a 9 +
  (120)*a 1*a 3^2*a 4*a 8*a 9 +
  (-144)*a 1*a 3^3*a 9^2 +
  (96)*a 1*a 2*a 5*a 7^3 +
  (-336)*a 1*a 2*a 5*a 6*a 7*a 8 +
  (432)*a 1*a 2*a 5*a 6^2*a 9 +
  (-48)*a 1*a 2*a 4*a 7^2*a 8 +
  (96)*a 1*a 2*a 4*a 6*a 8^2 +
  (144)*a 1*a 2*a 4*a 6*a 7*a 9 +
  (48)*a 1*a 2*a 3*a 7*a 8^2 +
  (-96)*a 1*a 2*a 3*a 7^2*a 9 +
  (-144)*a 1*a 2*a 3*a 6*a 8*a 9 +
  (-48)*a 1^2*a 5*a 7^2*a 8 +
  (192)*a 1^2*a 5*a 6*a 8^2 +
  (-144)*a 1^2*a 5*a 6*a 7*a 9 +
  (96)*a 1^2*a 4*a 7^2*a 9 +
  (-288)*a 1^2*a 4*a 6*a 8*a 9 +
  (-48)*a 1^2*a 3*a 7*a 8*a 9 +
  (432)*a 1^2*a 3*a 6*a 9^2

def cubicMinor_1345_1 (a : Fin 10→R) : R :=
  (288)*a 5^2*a 6*a 7^2 +
  (-864)*a 5^2*a 6^2*a 8 +
  (-48)*a 4*a 5*a 7^3 +
  (-72)*a 4*a 5*a 6*a 7*a 8 +
  (1944)*a 4*a 5*a 6^2*a 9 +
  (24)*a 4^2*a 7^2*a 8 +
  (144)*a 4^2*a 6*a 8^2 +
  (-648)*a 4^2*a 6*a 7*a 9 +
  (48)*a 3*a 5*a 7^2*a 8 +
  (288)*a 3*a 5*a 6*a 8^2 +
  (-1296)*a 3*a 5*a 6*a 7*a 9 +
  (-216)*a 3*a 4*a 7*a 8^2 +
  (720)*a 3*a 4*a 7^2*a 9 +
  (-216)*a 3*a 4*a 6*a 8*a 9 +
  (192)*a 3^2*a 8^3 +
  (-720)*a 3^2*a 7*a 8*a 9 +
  (1296)*a 3^2*a 6*a 9^2 +
  (144)*a 1*a 7^2*a 8^2 +
  (-576)*a 1*a 7^3*a 9 +
  (-576)*a 1*a 6*a 8^3 +
  (2592)*a 1*a 6*a 7*a 8*a 9 +
  (-3888)*a 1*a 6^2*a 9^2

theorem cubicMinor_1345_decomp (a : Fin 10→R) : cubicMinor_1345_poly a = (a 0)^0*cubicMinor_1345_0 a + (a 0)^1*cubicMinor_1345_1 a := by
  simp [cubicMinor_1345_poly,cubicMinor_1345_0,cubicMinor_1345_1] ; ring

theorem cubicMinor_1345_coeff_0 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_1_0 a)*(cubicMinor_345_0 a) + (1:R)*(cubicFourthRow_3_0 a)*(cubicMinor_145_0 a) + (-1:R)*(cubicFourthRow_4_0 a)*(cubicMinor_135_0 a) + (1:R)*(cubicFourthRow_5_0 a)*(cubicMinor_134_0 a) + (-1:R)*(cubicMinor_1345_0 a) = 0 := by
  unfold cubicFourthRow_1_0 cubicFourthRow_3_0 cubicFourthRow_4_0 cubicFourthRow_5_0 cubicMinor_1345_0 cubicMinor_134_0 cubicMinor_135_0 cubicMinor_145_0 cubicMinor_345_0
  ring

theorem cubicMinor_1345_coeff_1 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_1_1 a)*(cubicMinor_345_0 a) + (1:R)*(cubicFourthRow_3_1 a)*(cubicMinor_145_0 a) + (-1:R)*(cubicFourthRow_4_1 a)*(cubicMinor_135_0 a) + (1:R)*(cubicFourthRow_5_1 a)*(cubicMinor_134_0 a) + (-1:R)*(cubicMinor_1345_1 a) = 0 := by
  unfold cubicFourthRow_1_1 cubicFourthRow_3_1 cubicFourthRow_4_1 cubicFourthRow_5_1 cubicMinor_1345_1 cubicMinor_134_0 cubicMinor_135_0 cubicMinor_145_0 cubicMinor_345_0
  ring

theorem cubicMinor_1345_det (a : Fin 10→R) : (cubicMinor_1345 a).det = cubicMinor_1345_poly a := by
  rw [Matrix.det_succ_row (cubicMinor_1345 a) (Fin.last 3)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (-1:R)^3 * ternaryCubicDiscriminantMatrix a 3 1 * (cubicMinor_345 a).det + ((-1:R)^4 * ternaryCubicDiscriminantMatrix a 3 3 * (cubicMinor_145 a).det + ((-1:R)^5 * ternaryCubicDiscriminantMatrix a 3 4 * (cubicMinor_135 a).det + ((-1:R)^6 * ternaryCubicDiscriminantMatrix a 3 5 * (cubicMinor_134 a).det + 0))) = cubicMinor_1345_poly a
  rw [cubicMinor_345_det,cubicMinor_145_det,cubicMinor_135_det,cubicMinor_134_det]
  rw [cubicMinor_345_decomp,cubicMinor_145_decomp,cubicMinor_135_decomp,cubicMinor_134_decomp,cubicFourthRow_1_decomp,cubicFourthRow_3_decomp,cubicFourthRow_4_decomp,cubicFourthRow_5_decomp,cubicMinor_1345_decomp]
  have hcoeff0 := cubicMinor_1345_coeff_0 a
  have hcoeff1 := cubicMinor_1345_coeff_1 a
  generalize cubicFourthRow_1_0 a = z0, cubicFourthRow_1_1 a = z1, cubicFourthRow_3_0 a = z2, cubicFourthRow_3_1 a = z3, cubicFourthRow_4_0 a = z4, cubicFourthRow_4_1 a = z5, cubicFourthRow_5_0 a = z6, cubicFourthRow_5_1 a = z7, cubicMinor_1345_0 a = z8, cubicMinor_1345_1 a = z9, cubicMinor_134_0 a = z10, cubicMinor_135_0 a = z11, cubicMinor_145_0 a = z12, cubicMinor_345_0 a = z13 at hcoeff0 hcoeff1 ⊢
  linear_combination (a 0)^0 * hcoeff0 + (a 0)^1 * hcoeff1

end SelmerRank
