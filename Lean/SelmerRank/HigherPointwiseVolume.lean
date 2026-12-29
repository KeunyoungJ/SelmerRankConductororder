import SelmerRank.HigherBodyUpper

/-! Constant majorants on the compact part of a fundamental domain.
Only the measure of the domain and its intersection with the core enter. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
variable {Q G : Type} [Fintype Q] [MeasurableSpace G]

def pointwise (μ : Measure G) (W : Set G) (f : Q → ℝ) (q : Q) (_g : G) :=
  μ W * ENNReal.ofReal (f q)

theorem pointwise_finite (μ : Measure G) (W : Set G) (hW : μ W ≠ ⊤)
    (F S : Q → Set G) (hF : ∀ q, μ (F q) ≠ ⊤) (f : Q → ℝ) :
    bodyIntegral μ F S (pointwise μ W f) ≠ ⊤ := by
  apply ENNReal.sum_ne_top.mpr
  intro q _
  simp only [pointwise,lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hW ENNReal.ofReal_ne_top)
    (ne_top_of_le_ne_top (hF q) (measure_mono inter_subset_left))

theorem pointwise_eq (μ : Measure G) (W : Set G) (hW : μ W ≠ ⊤) (hw : μ W ≠ 0)
    (F S : Q → Set G) (hF : ∀ q, μ (F q) ≠ ⊤) (f : Q → ℝ) (hf : ∀ q, 0 ≤ f q) :
    normalizedBody μ W F S (pointwise μ W f) =
      ∑ q, (μ (F q ∩ S q)).toReal * f q := by
  unfold normalizedBody bodyIntegral
  simp only [pointwise,lintegral_const,Measure.restrict_apply_univ]
  rw [ENNReal.toReal_sum (fun q _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top hW ENNReal.ofReal_ne_top)
    (ne_top_of_le_ne_top (hF q) (measure_mono inter_subset_left)))]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hf q)]
  have hw' := ENNReal.toReal_pos hw hW
  field_simp

theorem pointwise_transfer (μ : Measure G) (W : Set G) (hW : μ W ≠ ⊤) (hw : μ W ≠ 0)
    (F : Q → Set G) (S : ℝ → Q → Set G) (hF : ∀ q, μ (F q) ≠ ⊤)
    (L : ℝ → ℝ → ℝ) (α a Z₀ : ℝ) (ha : 0 < a) (ha' : a < 5/6) (hz : 2 ≤ Z₀)
    (B : Q → ℝ) (hB : ∀ q, 0 ≤ B q)
    (hp : ∀ X Z, 0 < X → Z₀ ≤ Z → ∀ q, 0 ≤ α*L X Z + B q*Z^a) :
    UpperError (fun X Z =>
      normalizedBody μ W F (S Z) (pointwise μ W (fun q => α*L X Z + B q*Z^a)) -
        α*(∑ q, (μ (F q ∩ S Z q)).toReal)*L X Z) := by
  refine ⟨a,∑ q, (μ (F q)).toReal*B q,Z₀,ha,ha',
    Finset.sum_nonneg (fun q _ => mul_nonneg ENNReal.toReal_nonneg (hB q)),hz,fun X Z hX hZ => ?_⟩
  dsimp only
  rw [pointwise_eq μ W hW hw _ _ hF _ (hp X Z hX hZ),Finset.mul_sum,
    Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro q _
  rw [show (μ (F q ∩ S Z q)).toReal * (α * L X Z + B q * Z^a) -
    α * (μ (F q ∩ S Z q)).toReal * L X Z = (μ (F q ∩ S Z q)).toReal * B q * Z^a by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono (hF q) (measure_mono inter_subset_left)) (hB q))
    (Real.rpow_nonneg (by linarith) _)

end SelmerRank.HigherSiegel
