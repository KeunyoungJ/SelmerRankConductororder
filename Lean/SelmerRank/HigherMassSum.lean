import SelmerRank.HigherArchMass

/-! Summing window masses before estimating the truncation error. A
single tail bound per beta class controls the whole family. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal Pointwise
namespace SelmerRank.HigherSiegel
variable {G I Q : Type} [MeasurableSpace G] [Fintype I] [Fintype Q]

def bodyMass (μ : Measure G) (F S : Q → Set G) (w : I → ℝ≥0∞)
    (f : I → Q → G → ℝ≥0∞) :=
  ∑ q, ∑ i, w i * ∫⁻ g in F q ∩ S q, f i q g ∂μ

theorem sum_error (μ : Measure G) (F S : Q → Set G) (hS : ∀ q, MeasurableSet (S q))
    (w : I → ℝ≥0∞) (f : I → Q → G → ℝ≥0∞) (b : I → ℝ≥0∞) (V : ℝ≥0∞)
    (hm : ∀ i, w i * (∑ q, ∫⁻ g in F q, f i q g ∂μ) = V * b i)
    (C : Q → ℝ) (hC : ∀ q, 0 ≤ C q) (X : ℝ) (hX : 0 ≤ X)
    (ht : ∀ q, (∑ i, w i * ∫⁻ g in F q \ S q, f i q g ∂μ) ≤ ENNReal.ofReal (C q * X)) :
    bodyMass μ F S w f ≤ V * ∑ i, b i ∧
      V * ∑ i, b i ≤ bodyMass μ F S w f + ENNReal.ofReal ((∑ q, C q)*X) := by
  have h : V * (∑ i, b i) = bodyMass μ F S w f +
      ∑ q, ∑ i, w i * ∫⁻ g in F q \ S q, f i q g ∂μ := by
    rw [Finset.mul_sum]
    simp_rw [←hm,Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold bodyMass
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [←mul_add,lintegral_inter_add_sdiff _ _ (hS q)]
  rw [h]
  refine ⟨le_add_of_nonneg_right zero_le, add_le_add_right ?_ _⟩
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun q _ => mul_nonneg (hC q) hX)]
  exact Finset.sum_le_sum fun q _ => ht q

end SelmerRank.HigherSiegel
