import SelmerRank.TernaryCubicMinorFive12345Coefficients
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

private theorem cubicMinor_12345_laplace (M : Matrix (Fin 6) (Fin 6) R) :
  (M.submatrix ![0,1,2,3,4] ![1,2,3,4,5]).det = (-1:R)^4 * M 4 1 * (M.submatrix ![0,1,2,3] ![2,3,4,5]).det + ((-1:R)^5 * M 4 2 * (M.submatrix ![0,1,2,3] ![1,3,4,5]).det + ((-1:R)^6 * M 4 3 * (M.submatrix ![0,1,2,3] ![1,2,4,5]).det + ((-1:R)^7 * M 4 4 * (M.submatrix ![0,1,2,3] ![1,2,3,5]).det + ((-1:R)^8 * M 4 5 * (M.submatrix ![0,1,2,3] ![1,2,3,4]).det + 0)))) := by
  rw [Matrix.det_succ_row _ (Fin.last 4)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.submatrix_submatrix,Matrix.submatrix_apply]
  have hr : (![0,1,2,3,4] : Fin 5→Fin 6) ∘ (Fin.last 4).succAbove = ![0,1,2,3] := by
    funext x; fin_cases x <;> rfl
  have hc0 : (![1,2,3,4,5] : Fin 5→Fin 6) ∘ (0:Fin 5).succAbove = ![2,3,4,5] := by
    funext x; fin_cases x <;> rfl
  have hc1 : (![1,2,3,4,5] : Fin 5→Fin 6) ∘ (Fin.succ (0:Fin 4)).succAbove = ![1,3,4,5] := by
    funext x; fin_cases x <;> rfl
  have hc2 : (![1,2,3,4,5] : Fin 5→Fin 6) ∘ (Fin.succ (Fin.succ (0:Fin 3))).succAbove = ![1,2,4,5] := by
    funext x; fin_cases x <;> rfl
  have hc3 : (![1,2,3,4,5] : Fin 5→Fin 6) ∘ (Fin.succ (Fin.succ (Fin.succ (0:Fin 2)))).succAbove = ![1,2,3,5] := by
    funext x; fin_cases x <;> rfl
  have hc4 : (![1,2,3,4,5] : Fin 5→Fin 6) ∘ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0:Fin 1))))).succAbove = ![1,2,3,4] := by
    funext x; fin_cases x <;> rfl
  simp only [hr,hc0,hc1,hc2,hc3,hc4]
  rfl

theorem cubicMinor_12345_det (a : Fin 10→R) : (cubicMinor_12345 a).det = (a 0)^0*cubicMinor_12345_0 a + (a 0)^1*cubicMinor_12345_1 a + (a 0)^2*cubicMinor_12345_2 a := by
  have h : (cubicMinor_12345 a).det = (-1:R)^4 * ternaryCubicDiscriminantMatrix a 4 1 * (cubicMinor_2345 a).det + ((-1:R)^5 * ternaryCubicDiscriminantMatrix a 4 2 * (cubicMinor_1345 a).det + ((-1:R)^6 * ternaryCubicDiscriminantMatrix a 4 3 * (cubicMinor_1245 a).det + ((-1:R)^7 * ternaryCubicDiscriminantMatrix a 4 4 * (cubicMinor_1235 a).det + ((-1:R)^8 * ternaryCubicDiscriminantMatrix a 4 5 * (cubicMinor_1234 a).det + 0)))) := by
    simpa only [cubicMinor_12345,cubicMinor_2345,cubicMinor_1345,cubicMinor_1245,cubicMinor_1235,cubicMinor_1234] using cubicMinor_12345_laplace (ternaryCubicDiscriminantMatrix a)
  rw [h]
  rw [cubicMinor_2345_det,cubicMinor_1345_det,cubicMinor_1245_det,cubicMinor_1235_det,cubicMinor_1234_det]
  rw [cubicMinor_2345_decomp,cubicMinor_1345_decomp,cubicMinor_1245_decomp,cubicMinor_1235_decomp,cubicMinor_1234_decomp,cubicPenultimateRow_1_decomp,cubicPenultimateRow_2_decomp,cubicPenultimateRow_3_decomp,cubicPenultimateRow_4_decomp,cubicPenultimateRow_5_decomp]
  have hcoeff0 := cubicMinor_12345_coeff_0 a
  have hcoeff1 := cubicMinor_12345_coeff_1 a
  have hcoeff2 := cubicMinor_12345_coeff_2 a
  generalize cubicMinor_12345_0 a = z0, cubicMinor_12345_1 a = z1, cubicMinor_12345_2 a = z2, cubicMinor_1234_0 a = z3, cubicMinor_1234_1 a = z4, cubicMinor_1235_0 a = z5, cubicMinor_1235_1 a = z6, cubicMinor_1245_0 a = z7, cubicMinor_1245_1 a = z8, cubicMinor_1345_0 a = z9, cubicMinor_1345_1 a = z10, cubicMinor_2345_0 a = z11, cubicMinor_2345_1 a = z12, cubicPenultimateRow_1_0 a = z13, cubicPenultimateRow_1_1 a = z14, cubicPenultimateRow_2_0 a = z15, cubicPenultimateRow_2_1 a = z16, cubicPenultimateRow_3_0 a = z17, cubicPenultimateRow_4_0 a = z18, cubicPenultimateRow_5_0 a = z19 at hcoeff0 hcoeff1 hcoeff2 ⊢
  linear_combination (a 0)^0 * hcoeff0 + (a 0)^1 * hcoeff1 + (a 0)^2 * hcoeff2

end SelmerRank
