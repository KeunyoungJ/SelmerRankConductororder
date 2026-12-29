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

def cubicMinor_1245 (a : Fin 10→R) : Matrix (Fin 4) (Fin 4) R :=
  (ternaryCubicDiscriminantMatrix a).submatrix ![0,1,2,3] ![1,2,4,5]

def cubicMinor_1245_poly (a : Fin 10→R) : R :=
  (-24)*a 2*a 4^2*a 5^2*a 6 +
  (96)*a 2*a 3*a 5^3*a 6 +
  (24)*a 2*a 3*a 4^2*a 5*a 8 +
  (-24)*a 2*a 3*a 4^3*a 9 +
  (-96)*a 2*a 3^2*a 5^2*a 8 +
  (96)*a 2*a 3^2*a 4*a 5*a 9 +
  (-192)*a 2^2*a 5^2*a 6*a 7 +
  (240)*a 2^2*a 4*a 5*a 6*a 8 +
  (-144)*a 2^2*a 4^2*a 6*a 9 +
  (-288)*a 2^2*a 3*a 5*a 6*a 9 +
  (-48)*a 2^2*a 3*a 4*a 8^2 +
  (96)*a 2^2*a 3*a 4*a 7*a 9 +
  (96)*a 2^2*a 3^2*a 8*a 9 +
  (-192)*a 2^3*a 6*a 8^2 +
  (576)*a 2^3*a 6*a 7*a 9 +
  (24)*a 1*a 4^2*a 5^2*a 7 +
  (-24)*a 1*a 4^3*a 5*a 8 +
  (24)*a 1*a 4^4*a 9 +
  (-96)*a 1*a 3*a 5^3*a 7 +
  (96)*a 1*a 3*a 4*a 5^2*a 8 +
  (-120)*a 1*a 3*a 4^2*a 5*a 9 +
  (96)*a 1*a 3^2*a 5^2*a 9 +
  (192)*a 1*a 2*a 5^2*a 7^2 +
  (-96)*a 1*a 2*a 5^2*a 6*a 8 +
  (-240)*a 1*a 2*a 4*a 5*a 7*a 8 +
  (144)*a 1*a 2*a 4*a 5*a 6*a 9 +
  (48)*a 1*a 2*a 4^2*a 8^2 +
  (48)*a 1*a 2*a 4^2*a 7*a 9 +
  (96)*a 1*a 2*a 3*a 5*a 8^2 +
  (96)*a 1*a 2*a 3*a 5*a 7*a 9 +
  (-96)*a 1*a 2*a 3*a 4*a 8*a 9 +
  (-288)*a 1*a 2*a 3^2*a 9^2 +
  (192)*a 1*a 2^2*a 7*a 8^2 +
  (-576)*a 1*a 2^2*a 7^2*a 9 +
  (-96)*a 1^2*a 5^2*a 7*a 8 +
  (96)*a 1^2*a 4*a 5*a 8^2 +
  (144)*a 1^2*a 4*a 5*a 7*a 9 +
  (-144)*a 1^2*a 4^2*a 8*a 9 +
  (-288)*a 1^2*a 3*a 5*a 8*a 9 +
  (432)*a 1^2*a 3*a 4*a 9^2 +
  (-192)*a 1^2*a 2*a 8^3 +
  (576)*a 1^2*a 2*a 7*a 8*a 9 +
  (192)*a 1^3*a 8^2*a 9 +
  (-576)*a 1^3*a 7*a 9^2 +
  (576)*a 0*a 5^3*a 6*a 7 +
  (-288)*a 0*a 4*a 5^2*a 7^2 +
  (-576)*a 0*a 4*a 5^2*a 6*a 8 +
  (312)*a 0*a 4^2*a 5*a 7*a 8 +
  (648)*a 0*a 4^2*a 5*a 6*a 9 +
  (-24)*a 0*a 4^3*a 8^2 +
  (-216)*a 0*a 4^3*a 7*a 9 +
  (480)*a 0*a 3*a 5^2*a 7*a 8 +
  (-864)*a 0*a 3*a 5^2*a 6*a 9 +
  (-480)*a 0*a 3*a 4*a 5*a 8^2 +
  (-288)*a 0*a 3*a 4*a 5*a 7*a 9 +
  (576)*a 0*a 3*a 4^2*a 8*a 9 +
  (576)*a 0*a 3^2*a 5*a 8*a 9 +
  (-864)*a 0*a 3^2*a 4*a 9^2 +
  (576)*a 0*a 2*a 5*a 6*a 8^2 +
  (-1728)*a 0*a 2*a 5*a 6*a 7*a 9 +
  (-240)*a 0*a 2*a 4*a 7*a 8^2 +
  (864)*a 0*a 2*a 4*a 7^2*a 9 +
  (-432)*a 0*a 2*a 4*a 6*a 8*a 9 +
  (384)*a 0*a 2*a 3*a 8^3 +
  (-1440)*a 0*a 2*a 3*a 7*a 8*a 9 +
  (2592)*a 0*a 2*a 3*a 6*a 9^2 +
  (-96)*a 0*a 1*a 5*a 7*a 8^2 +
  (864)*a 0*a 1*a 5*a 6*a 8*a 9 +
  (96)*a 0*a 1*a 4*a 8^3 +
  (-144)*a 0*a 1*a 4*a 7*a 8*a 9 +
  (-1296)*a 0*a 1*a 4*a 6*a 9^2 +
  (-576)*a 0*a 1*a 3*a 8^2*a 9 +
  (1728)*a 0*a 1*a 3*a 7*a 9^2

def cubicMinor_1245_0 (a : Fin 10→R) : R :=
  (-24)*a 2*a 4^2*a 5^2*a 6 +
  (96)*a 2*a 3*a 5^3*a 6 +
  (24)*a 2*a 3*a 4^2*a 5*a 8 +
  (-24)*a 2*a 3*a 4^3*a 9 +
  (-96)*a 2*a 3^2*a 5^2*a 8 +
  (96)*a 2*a 3^2*a 4*a 5*a 9 +
  (-192)*a 2^2*a 5^2*a 6*a 7 +
  (240)*a 2^2*a 4*a 5*a 6*a 8 +
  (-144)*a 2^2*a 4^2*a 6*a 9 +
  (-288)*a 2^2*a 3*a 5*a 6*a 9 +
  (-48)*a 2^2*a 3*a 4*a 8^2 +
  (96)*a 2^2*a 3*a 4*a 7*a 9 +
  (96)*a 2^2*a 3^2*a 8*a 9 +
  (-192)*a 2^3*a 6*a 8^2 +
  (576)*a 2^3*a 6*a 7*a 9 +
  (24)*a 1*a 4^2*a 5^2*a 7 +
  (-24)*a 1*a 4^3*a 5*a 8 +
  (24)*a 1*a 4^4*a 9 +
  (-96)*a 1*a 3*a 5^3*a 7 +
  (96)*a 1*a 3*a 4*a 5^2*a 8 +
  (-120)*a 1*a 3*a 4^2*a 5*a 9 +
  (96)*a 1*a 3^2*a 5^2*a 9 +
  (192)*a 1*a 2*a 5^2*a 7^2 +
  (-96)*a 1*a 2*a 5^2*a 6*a 8 +
  (-240)*a 1*a 2*a 4*a 5*a 7*a 8 +
  (144)*a 1*a 2*a 4*a 5*a 6*a 9 +
  (48)*a 1*a 2*a 4^2*a 8^2 +
  (48)*a 1*a 2*a 4^2*a 7*a 9 +
  (96)*a 1*a 2*a 3*a 5*a 8^2 +
  (96)*a 1*a 2*a 3*a 5*a 7*a 9 +
  (-96)*a 1*a 2*a 3*a 4*a 8*a 9 +
  (-288)*a 1*a 2*a 3^2*a 9^2 +
  (192)*a 1*a 2^2*a 7*a 8^2 +
  (-576)*a 1*a 2^2*a 7^2*a 9 +
  (-96)*a 1^2*a 5^2*a 7*a 8 +
  (96)*a 1^2*a 4*a 5*a 8^2 +
  (144)*a 1^2*a 4*a 5*a 7*a 9 +
  (-144)*a 1^2*a 4^2*a 8*a 9 +
  (-288)*a 1^2*a 3*a 5*a 8*a 9 +
  (432)*a 1^2*a 3*a 4*a 9^2 +
  (-192)*a 1^2*a 2*a 8^3 +
  (576)*a 1^2*a 2*a 7*a 8*a 9 +
  (192)*a 1^3*a 8^2*a 9 +
  (-576)*a 1^3*a 7*a 9^2

def cubicMinor_1245_1 (a : Fin 10→R) : R :=
  (576)*a 5^3*a 6*a 7 +
  (-288)*a 4*a 5^2*a 7^2 +
  (-576)*a 4*a 5^2*a 6*a 8 +
  (312)*a 4^2*a 5*a 7*a 8 +
  (648)*a 4^2*a 5*a 6*a 9 +
  (-24)*a 4^3*a 8^2 +
  (-216)*a 4^3*a 7*a 9 +
  (480)*a 3*a 5^2*a 7*a 8 +
  (-864)*a 3*a 5^2*a 6*a 9 +
  (-480)*a 3*a 4*a 5*a 8^2 +
  (-288)*a 3*a 4*a 5*a 7*a 9 +
  (576)*a 3*a 4^2*a 8*a 9 +
  (576)*a 3^2*a 5*a 8*a 9 +
  (-864)*a 3^2*a 4*a 9^2 +
  (576)*a 2*a 5*a 6*a 8^2 +
  (-1728)*a 2*a 5*a 6*a 7*a 9 +
  (-240)*a 2*a 4*a 7*a 8^2 +
  (864)*a 2*a 4*a 7^2*a 9 +
  (-432)*a 2*a 4*a 6*a 8*a 9 +
  (384)*a 2*a 3*a 8^3 +
  (-1440)*a 2*a 3*a 7*a 8*a 9 +
  (2592)*a 2*a 3*a 6*a 9^2 +
  (-96)*a 1*a 5*a 7*a 8^2 +
  (864)*a 1*a 5*a 6*a 8*a 9 +
  (96)*a 1*a 4*a 8^3 +
  (-144)*a 1*a 4*a 7*a 8*a 9 +
  (-1296)*a 1*a 4*a 6*a 9^2 +
  (-576)*a 1*a 3*a 8^2*a 9 +
  (1728)*a 1*a 3*a 7*a 9^2

theorem cubicMinor_1245_decomp (a : Fin 10→R) : cubicMinor_1245_poly a = (a 0)^0*cubicMinor_1245_0 a + (a 0)^1*cubicMinor_1245_1 a := by
  simp [cubicMinor_1245_poly,cubicMinor_1245_0,cubicMinor_1245_1] ; ring

theorem cubicMinor_1245_coeff_0 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_1_0 a)*(cubicMinor_245_0 a) + (1:R)*(cubicFourthRow_2_0 a)*(cubicMinor_145_0 a) + (-1:R)*(cubicFourthRow_4_0 a)*(cubicMinor_125_0 a) + (1:R)*(cubicFourthRow_5_0 a)*(cubicMinor_124_0 a) + (-1:R)*(cubicMinor_1245_0 a) = 0 := by
  unfold cubicFourthRow_1_0 cubicFourthRow_2_0 cubicFourthRow_4_0 cubicFourthRow_5_0 cubicMinor_1245_0 cubicMinor_124_0 cubicMinor_125_0 cubicMinor_145_0 cubicMinor_245_0
  ring

theorem cubicMinor_1245_coeff_1 (a : Fin 10→R) :
  (-1:R)*(cubicFourthRow_1_1 a)*(cubicMinor_245_0 a) + (1:R)*(cubicFourthRow_2_1 a)*(cubicMinor_145_0 a) + (-1:R)*(cubicFourthRow_4_1 a)*(cubicMinor_125_0 a) + (1:R)*(cubicFourthRow_5_1 a)*(cubicMinor_124_0 a) + (-1:R)*(cubicMinor_1245_1 a) = 0 := by
  unfold cubicFourthRow_1_1 cubicFourthRow_2_1 cubicFourthRow_4_1 cubicFourthRow_5_1 cubicMinor_1245_1 cubicMinor_124_0 cubicMinor_125_0 cubicMinor_145_0 cubicMinor_245_0
  ring

theorem cubicMinor_1245_det (a : Fin 10→R) : (cubicMinor_1245 a).det = cubicMinor_1245_poly a := by
  rw [Matrix.det_succ_row (cubicMinor_1245 a) (Fin.last 3)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (-1:R)^3 * ternaryCubicDiscriminantMatrix a 3 1 * (cubicMinor_245 a).det + ((-1:R)^4 * ternaryCubicDiscriminantMatrix a 3 2 * (cubicMinor_145 a).det + ((-1:R)^5 * ternaryCubicDiscriminantMatrix a 3 4 * (cubicMinor_125 a).det + ((-1:R)^6 * ternaryCubicDiscriminantMatrix a 3 5 * (cubicMinor_124 a).det + 0))) = cubicMinor_1245_poly a
  rw [cubicMinor_245_det,cubicMinor_145_det,cubicMinor_125_det,cubicMinor_124_det]
  rw [cubicMinor_245_decomp,cubicMinor_145_decomp,cubicMinor_125_decomp,cubicMinor_124_decomp,cubicFourthRow_1_decomp,cubicFourthRow_2_decomp,cubicFourthRow_4_decomp,cubicFourthRow_5_decomp,cubicMinor_1245_decomp]
  have hcoeff0 := cubicMinor_1245_coeff_0 a
  have hcoeff1 := cubicMinor_1245_coeff_1 a
  generalize cubicFourthRow_1_0 a = z0, cubicFourthRow_1_1 a = z1, cubicFourthRow_2_0 a = z2, cubicFourthRow_2_1 a = z3, cubicFourthRow_4_0 a = z4, cubicFourthRow_4_1 a = z5, cubicFourthRow_5_0 a = z6, cubicFourthRow_5_1 a = z7, cubicMinor_1245_0 a = z8, cubicMinor_1245_1 a = z9, cubicMinor_124_0 a = z10, cubicMinor_125_0 a = z11, cubicMinor_145_0 a = z12, cubicMinor_245_0 a = z13 at hcoeff0 hcoeff1 ⊢
  linear_combination (a 0)^0 * hcoeff0 + (a 0)^1 * hcoeff1

end SelmerRank
