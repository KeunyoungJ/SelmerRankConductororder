import SelmerRank.HigherBodyError
import SelmerRank.HigherShellSignedTransfer

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticComparison
variable {Q G I : Type} [Fintype Q] [Fintype I] [MeasurableSpace G]

theorem body_signed (μ : Measure G) (W : Set G) (F S : Q → Set G)
    (hW : 0 < (μ W).toReal) (hfin : ∀ q, μ (F q ∩ S q) ≠ ⊤)
    (w : I → ℝ≥0∞) (f : I → Q → G → ℝ≥0∞) (hf : ∀ i q, Measurable (f i q))
    (e : Q → G → ℝ≥0∞) (c : Q → ℝ) (hc : ∀ q, 0 ≤ c q)
    (z m : ℝ) (hz : 0 ≤ z) (hm : 0 ≤ m)
    (h : ∀ q, ∀ᵐ g ∂μ.restrict (F q ∩ S q),
      (∑ i, w i * f i q g) ≠ ⊤ ∧
       |(∑ i, w i * f i q g).toReal - (μ W).toReal * m| ≤
         (μ W).toReal * (c q * z) + (e q g).toReal)
    (E : ℝ) (he : ∀ q, (∫⁻ g in F q ∩ S q,e q g ∂μ) ≤ ENNReal.ofReal E)
    (hE : 0 ≤ E) (V : ℝ) (hv : ∀ q, (μ (F q ∩ S q)).toReal ≤ V) :
    |(bodyMass μ F S w f).toReal / (μ W).toReal - m * (∑ q, (μ (F q ∩ S q)).toReal)| ≤
      (∑ q, c q)*V*z + (Fintype.card Q:ℝ) * E / (μ W).toReal := by
  have h₀ := body_mass_error μ F S w f e hf hfin
    (fun q => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he q))
    ((μ W).toReal*m) (fun q => (μ W).toReal * (c q * z)) (mul_nonneg hW.le hm)
    (fun q => mul_nonneg hW.le (mul_nonneg (hc q) hz)) h
  rw [div_sub' hW.ne',abs_div,abs_of_nonneg hW.le,←mul_assoc]
  refine (div_le_div_of_nonneg_right h₀ hW.le).trans ?_
  rw [div_le_iff₀ hW,Finset.sum_add_distrib,add_mul,div_mul_cancel₀ _ hW.ne']
  refine add_le_add ?_ ?_
  · rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    have h₁ := mul_le_mul_of_nonneg_left (hv q) (mul_nonneg hW.le (mul_nonneg (hc q) hz))
    exact h₁.trans_eq (by ring)
  · rw [←Finset.card_univ,←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum fun q _ => (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he q)).trans_eq
      (ENNReal.toReal_ofReal hE)

theorem signed_saving (A B : ℝ → ℝ → ℝ) (a C : ℝ)
    (ha : 0 < a) (ha' : a < 5/6) (hC : 0 ≤ C) (hB : UniformShellSaving B)
    (h : ∀ X Z, 0 < X → 2 ≤ Z → |A X Z| ≤ C*Z^a + |B X Z|) : UniformShellSaving A := by
  obtain ⟨b,D,Y,hb,hb',hD,hY,h'⟩ := hB
  refine ⟨max a b,C+D,Y,ha.trans_le (le_max_left _ _),max_lt ha' hb',add_nonneg hC hD,hY,?_⟩
  intro X Z hx hz
  have hZ : 1 ≤ Z := by linarith
  rw [add_mul]
  exact (h X Z hx (hY.trans hz)).trans (add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hZ (le_max_left _ _)) hC)
    ((h' X Z hx hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ (le_max_right _ _)) hD)))

end SelmerRank.HigherSiegel
