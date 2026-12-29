import SelmerRank.RepresentationTorusFactors
import SelmerRank.QuarticFirstOrder

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank

variable {F : Type} [Field F] [Algebra ℝ F]

/-- The determinant-twisted binary quartic action has weights
-2,-1,0,1,2 in the actual coefficient order used by cuspData2. -/
theorem quarticTorus_weight (f : BinaryQuartic F) (x : ℕ → ℝ) (i : Fin 5) :
    (f.transform !![algebraMap ℝ F (Real.exp (-x 0)),0;0,1]).coeffs i =
      algebraMap ℝ F (Real.exp (logWeight 1 1 x (cuspData2.weights.getD i.val [])))*f.coeffs i := by
  let t := algebraMap ℝ F (Real.exp (-x 0))
  have ht : t≠0 := (map_ne_zero _).mpr (Real.exp_pos _).ne'
  change (f.transform !![t,0;0,1]).coeffs i=_
  rw [BinaryQuartic.transform_diagonal f t ht]
  have ht₂ : t^2=algebraMap ℝ F (Real.exp (-2*x 0)) := by
    unfold t
    rw [← map_pow,← Real.exp_nat_mul]
    congr 2
    ring
  have hi₁ : t⁻¹=algebraMap ℝ F (Real.exp (x 0)) := by
    unfold t
    rw [← map_inv₀,← Real.exp_neg,neg_neg]
  have hi₂ : (t^2)⁻¹=algebraMap ℝ F (Real.exp (2*x 0)) := by
    rw [ht₂,← map_inv₀,← Real.exp_neg]
    congr 2
    ring
  fin_cases i <;> norm_num [BinaryQuartic.coeffs,cuspData2,logWeight]
  · left
    rw [ht₂,neg_mul]
  · exact Or.inl rfl
  · rw [div_eq_mul_inv,hi₁,mul_comm]
  · rw [div_eq_mul_inv,hi₂,mul_comm]

end SelmerRank
