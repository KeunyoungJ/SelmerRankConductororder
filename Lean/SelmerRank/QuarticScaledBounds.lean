import SelmerRank.QuarticScaledArch

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank.QuarticPoint

theorem scaledIdentity_bound {F : Type} [RCLike F]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (s : F) (hs : s ≠ 0)
    (C : ℝ) (hA : ‖W.a₄/s^2‖ ≤ C) (hB : ‖W.a₆/s^3‖ ≤ C) (i : Fin 5) :
    ‖(scaledIdentity W s hs).val.val.coeffs i‖ ≤ ‖s‖*(6*(1+2*C)) := by
  have hC := (norm_nonneg _).trans hA
  rw [scaledIdentity_val,BinaryQuartic.scaleCoeffs_coeffs,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [norm_div,norm_pow] at hA hB
  fin_cases i <;> simp [BinaryQuartic.coeffs,trivialQuartic,norm_mul] <;> linarith

theorem realRoot_bound (A B x C : ℝ) (hA : |A| ≤ C) (hB : |B| ≤ C)
    (hx : x^3+A*x+B=0) : |x| ≤ 1+2*C ∧ x^2 ≤ 1+2*C := by
  have hC := (abs_nonneg _).trans hA
  have hs : x^2 ≤ 1 + 2*C := by
    rcases le_or_gt |x| 1 with h|h
    · nlinarith [sq_abs x,abs_nonneg x]
    · have he : |x| * |x^2+A| = |B| := by
        rw [←abs_mul,show x*(x^2+A) = -B by linear_combination hx,abs_neg]
      have h' : |x^2+A| ≤ |B| := by
        rw [←he]
        exact le_mul_of_one_le_left (abs_nonneg _) h.le
      linarith [le_abs_self (x^2+A),neg_le_abs A]
  refine ⟨?_,hs⟩
  rcases le_or_gt |x| 1 with h|h
  · linarith
  · nlinarith [sq_abs x]

theorem RealRootTriple.scaledLow_bound {W : WeierstrassCurve ℝ} [W.IsShortNF] [W.IsElliptic]
    (t : RealRootTriple W) (s : ℝ) (hs : 0 < s)
    (C : ℝ) (hA : ‖W.a₄/s^2‖ ≤ C) (hB : ‖W.a₆/s^3‖ ≤ C) (i : Fin 5) :
    ‖(t.scaledLow s hs).val.val.coeffs i‖ ≤ ‖s‖*(6*(1+2*C)) := by
  have hC := (norm_nonneg _).trans hA
  obtain ⟨hx,hxx⟩ := realRoot_bound (W.a₄/s^2) (W.a₆/s^3) (t.a/s) C hA hB (t.scaledLeast s hs).1
  rw [t.scaledLow_val,BinaryQuartic.scaleCoeffs_coeffs,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h₄ : |-3*(t.a/s)^2-4*(W.a₄/s^2)| ≤ 6*(1+2*C) := by
    rw [Real.norm_eq_abs,abs_le] at hA
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (t.a/s)]
  rw [abs_div] at hx
  rw [neg_mul] at h₄
  fin_cases i <;> simp [BinaryQuartic.coeffs,pointQuartic,Real.norm_eq_abs] <;> linarith

end SelmerRank.QuarticPoint
