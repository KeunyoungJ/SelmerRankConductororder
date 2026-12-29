import SelmerRank.TernaryCubicDiscriminantMinors
import SelmerRank.HigherInvariantPairs
import SelmerRank.TernaryCubicDiscriminantCoefficient0
import SelmerRank.TernaryCubicDiscriminantCoefficient1
import SelmerRank.TernaryCubicDiscriminantCoefficient2
import SelmerRank.TernaryCubicDiscriminantCoefficient3
import SelmerRank.TernaryCubicDiscriminantCoefficient4
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

private theorem cubicDiscriminant_laplace (M : Matrix (Fin 6) (Fin 6) R) :
  M.det = (-1:R)^5*M 5 0*(M.submatrix ![0,1,2,3,4] ![1,2,3,4,5]).det + ((-1:R)^6*M 5 1*(M.submatrix ![0,1,2,3,4] ![0,2,3,4,5]).det + ((-1:R)^7*M 5 2*(M.submatrix ![0,1,2,3,4] ![0,1,3,4,5]).det + ((-1:R)^8*M 5 3*(M.submatrix ![0,1,2,3,4] ![0,1,2,4,5]).det + ((-1:R)^9*M 5 4*(M.submatrix ![0,1,2,3,4] ![0,1,2,3,5]).det + ((-1:R)^10*M 5 5*(M.submatrix ![0,1,2,3,4] ![0,1,2,3,4]).det+0))))) := by
  rw [Matrix.det_succ_row _ (Fin.last 5)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  have hr : (Fin.last 5).succAbove = (![0,1,2,3,4] : Fin 5→Fin 6) := by
    funext x; fin_cases x <;> rfl
  have hc0 : (0:Fin 6).succAbove = (![1,2,3,4,5] : Fin 5→Fin 6) := by
    funext x; fin_cases x <;> rfl
  have hc1 : (Fin.succ (0:Fin 5)).succAbove = (![0,2,3,4,5] : Fin 5→Fin 6) := by
    funext x; fin_cases x <;> rfl
  have hc2 : (Fin.succ (Fin.succ (0:Fin 4))).succAbove = (![0,1,3,4,5] : Fin 5→Fin 6) := by
    funext x; fin_cases x <;> rfl
  have hc3 : (Fin.succ (Fin.succ (Fin.succ (0:Fin 3)))).succAbove = (![0,1,2,4,5] : Fin 5→Fin 6) := by
    funext x; fin_cases x <;> rfl
  have hc4 : (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0:Fin 2))))).succAbove = (![0,1,2,3,5] : Fin 5→Fin 6) := by
    funext x; fin_cases x <;> rfl
  have hc5 : (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0:Fin 1)))))).succAbove = (![0,1,2,3,4] : Fin 5→Fin 6) := by
    funext x; fin_cases x <;> rfl
  simp only [hr,hc0,hc1,hc2,hc3,hc4,hc5]
  rfl

theorem ternaryCubic_discriminant_invariants (a : Fin 10→R) :
    ternaryCubicDiscriminant a = -8*((ternaryCubic_c4 a)^3-(ternaryCubic_c6 a)^2) := by
  have h : ternaryCubicDiscriminant a = (-1:R)^5*ternaryCubicDiscriminantMatrix a 5 0*(cubicMinor_12345 a).det + ((-1:R)^6*ternaryCubicDiscriminantMatrix a 5 1*(cubicMinor_02345 a).det + ((-1:R)^7*ternaryCubicDiscriminantMatrix a 5 2*(cubicMinor_01345 a).det + ((-1:R)^8*ternaryCubicDiscriminantMatrix a 5 3*(cubicMinor_01245 a).det + ((-1:R)^9*ternaryCubicDiscriminantMatrix a 5 4*(cubicMinor_01235 a).det + ((-1:R)^10*ternaryCubicDiscriminantMatrix a 5 5*(cubicMinor_01234 a).det+0))))) := by
    simpa only [ternaryCubicDiscriminant,cubicMinor_12345,cubicMinor_02345,cubicMinor_01345,cubicMinor_01245,cubicMinor_01235,cubicMinor_01234] using cubicDiscriminant_laplace (ternaryCubicDiscriminantMatrix a)
  rw [h]
  rw [cubicMinor_12345_det,cubicMinor_02345_det,cubicMinor_01345_det,cubicMinor_01245_det,cubicMinor_01235_det,cubicMinor_01234_det, cubicLastRow_0_decomp,cubicLastRow_1_decomp,cubicLastRow_2_decomp,cubicLastRow_3_decomp,cubicLastRow_4_decomp,cubicLastRow_5_decomp,cubicC4_decomp,cubicC6_decomp]
  have hcoeff0 := cubicDiscriminant_coeff_0 a
  have hcoeff1 := cubicDiscriminant_coeff_1 a
  have hcoeff2 := cubicDiscriminant_coeff_2 a
  have hcoeff3 := cubicDiscriminant_coeff_3 a
  have hcoeff4 := cubicDiscriminant_coeff_4 a
  generalize cubicC4_0 a = z0, cubicC4_1 a = z1, cubicC6_0 a = z2, cubicC6_1 a = z3, cubicC6_2 a = z4, cubicLastRow_0_0 a = z5, cubicLastRow_0_1 a = z6, cubicLastRow_1_0 a = z7, cubicLastRow_1_1 a = z8, cubicLastRow_2_0 a = z9, cubicLastRow_2_1 a = z10, cubicLastRow_3_0 a = z11, cubicLastRow_4_0 a = z12, cubicLastRow_5_0 a = z13, cubicMinor_01234_0 a = z14, cubicMinor_01234_1 a = z15, cubicMinor_01234_2 a = z16, cubicMinor_01234_3 a = z17, cubicMinor_01235_0 a = z18, cubicMinor_01235_1 a = z19, cubicMinor_01235_2 a = z20, cubicMinor_01235_3 a = z21, cubicMinor_01245_0 a = z22, cubicMinor_01245_1 a = z23, cubicMinor_01245_2 a = z24, cubicMinor_01245_3 a = z25, cubicMinor_01345_0 a = z26, cubicMinor_01345_1 a = z27, cubicMinor_01345_2 a = z28, cubicMinor_01345_3 a = z29, cubicMinor_02345_0 a = z30, cubicMinor_02345_1 a = z31, cubicMinor_02345_2 a = z32, cubicMinor_02345_3 a = z33, cubicMinor_12345_0 a = z34, cubicMinor_12345_1 a = z35, cubicMinor_12345_2 a = z36 at hcoeff0 hcoeff1 hcoeff2 hcoeff3 hcoeff4 ⊢
  linear_combination (a 0)^0 * hcoeff0 + (a 0)^1 * hcoeff1 + (a 0)^2 * hcoeff2 + (a 0)^3 * hcoeff3 + (a 0)^4 * hcoeff4


theorem ternaryCubicDiscriminant_polynomial_invariants :
    ternaryCubicDiscriminantData.polynomial=
      -8*((ternaryCubic_c4 (X : Fin 10→MvPolynomial (Fin 10) ℤ))^3-
        (ternaryCubic_c6 (X : Fin 10→MvPolynomial (Fin 10) ℤ))^2) := by
  change ternaryCubicDiscriminant (X : Fin 10→MvPolynomial (Fin 10) ℤ)=_
  exact ternaryCubic_discriminant_invariants X

theorem fisherCubicIntegralInvariants_proved : FisherCubicIntegralInvariantsInput :=
  ⟨ternaryCubic_c4 X,ternaryCubic_c6 X,ternaryCubicDiscriminant_polynomial_invariants⟩

def ternaryCubicExplicitInvariantPair : IntegralInvariantDiscriminant ternaryCubicDeltaStarData where
  A := ternaryCubicAStar
  B := ternaryCubicBStar
  disc_formula := by
    change MvPolynomial.C (-157464:ℤ)*ternaryCubicDiscriminantData.polynomial=_
    unfold ternaryCubicAStar ternaryCubicBStar
    rw [ternaryCubicDiscriminant_polynomial_invariants,invariantPair_clearing]
    rw [show MvPolynomial.C (-157464:ℤ)=(-157464:MvPolynomial (Fin 10) ℤ) by rw [map_neg,map_ofNat]]
    ring

end SelmerRank
