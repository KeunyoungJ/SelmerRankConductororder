import SelmerRank.HigherBodyUpper

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace SelmerRank.HigherSiegel
variable {G Q I : Type} [MeasurableSpace G] [Fintype Q] [Fintype I]

theorem body_integral_error (μ : Measure G) (D : Set G) (f e : G → ℝ≥0∞)
    (hf : Measurable f) (hfin : μ D ≠ ⊤) (he : (∫⁻ g in D,e g ∂μ) ≠ ⊤)
    (m c : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (h : ∀ᵐ g ∂μ.restrict D, f g ≠ ⊤ ∧ |(f g).toReal - m| ≤ c + (e g).toReal) :
    (∫⁻ g in D,f g ∂μ) ≠ ⊤ ∧
    |(∫⁻ g in D,f g ∂μ).toReal - m * (μ D).toReal| ≤ c * (μ D).toReal + (∫⁻ g in D,e g ∂μ).toReal := by
  have h₁ : (∫⁻ g in D,f g ∂μ) ≤ ENNReal.ofReal (m+c) * μ D + (∫⁻ g in D,e g ∂μ) := by
    rw [←setLIntegral_const,←lintegral_add_left measurable_const]
    apply lintegral_mono_ae
    filter_upwards [h] with g hg
    by_cases hz : e g = ⊤
    · simp [hz]
    rw [←ENNReal.ofReal_toReal hg.1,←ENNReal.ofReal_toReal hz,←ENNReal.ofReal_add (add_nonneg hm hc)
      ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hg.2).2])
  have ht := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,he⟩) h₁
  have h₂ : ENNReal.ofReal m * μ D ≤ ENNReal.ofReal c * μ D + (∫⁻ g in D,f g ∂μ) + (∫⁻ g in D,e g ∂μ) := by
    rw [←setLIntegral_const,←setLIntegral_const,←lintegral_add_left measurable_const,
      ←lintegral_add_left (show Measurable (fun x => ENNReal.ofReal c + f x) from measurable_const.add hf)]
    apply lintegral_mono_ae
    filter_upwards [h] with g hg
    by_cases hz : e g = ⊤
    · simp [hz]
    rw [←ENNReal.ofReal_toReal hg.1,←ENNReal.ofReal_toReal hz,
      ←ENNReal.ofReal_add hc ENNReal.toReal_nonneg,
      ←ENNReal.ofReal_add (add_nonneg hc ENNReal.toReal_nonneg) ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hg.2).1])
  have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,he⟩) h₁
  have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,ht⟩,he⟩) h₂
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) he,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (add_nonneg hm hc)] at hu
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,ht⟩) he,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ht,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hm,ENNReal.toReal_ofReal hc] at hl
  exact ⟨ht,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem body_mass_error (μ : Measure G) (F S : Q → Set G)
    (w : I → ℝ≥0∞) (f : I → Q → G → ℝ≥0∞) (e : Q → G → ℝ≥0∞)
    (hf : ∀ i q, Measurable (f i q)) (hfin : ∀ q, μ (F q ∩ S q) ≠ ⊤)
    (he : ∀ q, (∫⁻ g in F q ∩ S q,e q g ∂μ) ≠ ⊤)
    (m : ℝ) (c : Q → ℝ) (hm : 0 ≤ m) (hc : ∀ q, 0 ≤ c q)
    (h : ∀ q, ∀ᵐ g ∂μ.restrict (F q ∩ S q),
      (∑ i, w i * f i q g) ≠ ⊤ ∧
       |(∑ i, w i * f i q g).toReal - m| ≤ c q + (e q g).toReal) :
    |(bodyMass μ F S w f).toReal - m * (∑ q, (μ (F q ∩ S q)).toReal)| ≤
      ∑ q, (c q * (μ (F q ∩ S q)).toReal + (∫⁻ g in F q ∩ S q,e q g ∂μ).toReal) := by
  let u := fun q g => ∑ i, w i * f i q g
  have heq (q : Q) : (∑ i, w i * ∫⁻ g in F q ∩ S q, f i q g ∂μ) =
      ∫⁻ g in F q ∩ S q, u q g ∂μ := by
    simp_rw [←lintegral_const_mul _ (hf _ _)]
    exact (lintegral_finsetSum _ (fun i _ => measurable_const.mul (hf i q))).symm
  have hb (q : Q) := body_integral_error μ (F q ∩ S q) (u q) (e q)
    (Finset.measurable_sum _ (fun i _ => measurable_const.mul (hf i q))) (hfin q) (he q)
    m (c q) hm (hc q) (h q)
  unfold bodyMass
  simp_rw [heq]
  rw [ENNReal.toReal_sum (fun q _ => (hb q).1),Finset.mul_sum,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => (hb q).2)

end SelmerRank.HigherSiegel
