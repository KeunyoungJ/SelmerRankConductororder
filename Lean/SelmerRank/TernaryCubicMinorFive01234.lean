import SelmerRank.TernaryCubicMinorFive01234Coefficients
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

private theorem cubicMinor_01234_laplace (M : Matrix (Fin 6) (Fin 6) R) :
  (M.submatrix ![0,1,2,3,4] ![0,1,2,3,4]).det = (-1:R)^4 * M 4 0 * (M.submatrix ![0,1,2,3] ![1,2,3,4]).det + ((-1:R)^5 * M 4 1 * (M.submatrix ![0,1,2,3] ![0,2,3,4]).det + ((-1:R)^6 * M 4 2 * (M.submatrix ![0,1,2,3] ![0,1,3,4]).det + ((-1:R)^7 * M 4 3 * (M.submatrix ![0,1,2,3] ![0,1,2,4]).det + ((-1:R)^8 * M 4 4 * (M.submatrix ![0,1,2,3] ![0,1,2,3]).det + 0)))) := by
  rw [Matrix.det_succ_row _ (Fin.last 4)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.submatrix_submatrix,Matrix.submatrix_apply]
  have hr : (![0,1,2,3,4] : Fin 5→Fin 6) ∘ (Fin.last 4).succAbove = ![0,1,2,3] := by
    funext x; fin_cases x <;> rfl
  have hc0 : (![0,1,2,3,4] : Fin 5→Fin 6) ∘ (0:Fin 5).succAbove = ![1,2,3,4] := by
    funext x; fin_cases x <;> rfl
  have hc1 : (![0,1,2,3,4] : Fin 5→Fin 6) ∘ (Fin.succ (0:Fin 4)).succAbove = ![0,2,3,4] := by
    funext x; fin_cases x <;> rfl
  have hc2 : (![0,1,2,3,4] : Fin 5→Fin 6) ∘ (Fin.succ (Fin.succ (0:Fin 3))).succAbove = ![0,1,3,4] := by
    funext x; fin_cases x <;> rfl
  have hc3 : (![0,1,2,3,4] : Fin 5→Fin 6) ∘ (Fin.succ (Fin.succ (Fin.succ (0:Fin 2)))).succAbove = ![0,1,2,4] := by
    funext x; fin_cases x <;> rfl
  have hc4 : (![0,1,2,3,4] : Fin 5→Fin 6) ∘ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0:Fin 1))))).succAbove = ![0,1,2,3] := by
    funext x; fin_cases x <;> rfl
  simp only [hr,hc0,hc1,hc2,hc3,hc4]
  rfl

theorem cubicMinor_01234_det (a : Fin 10→R) : (cubicMinor_01234 a).det = (a 0)^0*cubicMinor_01234_0 a + (a 0)^1*cubicMinor_01234_1 a + (a 0)^2*cubicMinor_01234_2 a + (a 0)^3*cubicMinor_01234_3 a := by
  have h : (cubicMinor_01234 a).det = (-1:R)^4 * ternaryCubicDiscriminantMatrix a 4 0 * (cubicMinor_1234 a).det + ((-1:R)^5 * ternaryCubicDiscriminantMatrix a 4 1 * (cubicMinor_0234 a).det + ((-1:R)^6 * ternaryCubicDiscriminantMatrix a 4 2 * (cubicMinor_0134 a).det + ((-1:R)^7 * ternaryCubicDiscriminantMatrix a 4 3 * (cubicMinor_0124 a).det + ((-1:R)^8 * ternaryCubicDiscriminantMatrix a 4 4 * (cubicMinor_0123 a).det + 0)))) := by
    simpa only [cubicMinor_01234,cubicMinor_1234,cubicMinor_0234,cubicMinor_0134,cubicMinor_0124,cubicMinor_0123] using cubicMinor_01234_laplace (ternaryCubicDiscriminantMatrix a)
  rw [h]
  rw [cubicMinor_1234_det,cubicMinor_0234_det,cubicMinor_0134_det,cubicMinor_0124_det,cubicMinor_0123_det]
  rw [cubicMinor_1234_decomp,cubicMinor_0234_decomp,cubicMinor_0134_decomp,cubicMinor_0124_decomp,cubicMinor_0123_decomp,cubicPenultimateRow_0_decomp,cubicPenultimateRow_1_decomp,cubicPenultimateRow_2_decomp,cubicPenultimateRow_3_decomp,cubicPenultimateRow_4_decomp]
  have hcoeff0 := cubicMinor_01234_coeff_0 a
  have hcoeff1 := cubicMinor_01234_coeff_1 a
  have hcoeff2 := cubicMinor_01234_coeff_2 a
  have hcoeff3 := cubicMinor_01234_coeff_3 a
  generalize cubicMinor_01234_0 a = z0, cubicMinor_01234_1 a = z1, cubicMinor_01234_2 a = z2, cubicMinor_01234_3 a = z3, cubicMinor_0123_0 a = z4, cubicMinor_0123_1 a = z5, cubicMinor_0123_2 a = z6, cubicMinor_0124_0 a = z7, cubicMinor_0124_1 a = z8, cubicMinor_0124_2 a = z9, cubicMinor_0134_0 a = z10, cubicMinor_0134_1 a = z11, cubicMinor_0134_2 a = z12, cubicMinor_0234_0 a = z13, cubicMinor_0234_1 a = z14, cubicMinor_0234_2 a = z15, cubicMinor_1234_0 a = z16, cubicMinor_1234_1 a = z17, cubicPenultimateRow_0_0 a = z18, cubicPenultimateRow_0_1 a = z19, cubicPenultimateRow_1_0 a = z20, cubicPenultimateRow_1_1 a = z21, cubicPenultimateRow_2_0 a = z22, cubicPenultimateRow_2_1 a = z23, cubicPenultimateRow_3_0 a = z24, cubicPenultimateRow_4_0 a = z25 at hcoeff0 hcoeff1 hcoeff2 hcoeff3 ⊢
  linear_combination (a 0)^0 * hcoeff0 + (a 0)^1 * hcoeff1 + (a 0)^2 * hcoeff2 + (a 0)^3 * hcoeff3

end SelmerRank
