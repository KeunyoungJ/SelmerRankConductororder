import SelmerRank.QuarticConductorHaar

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix NumberField MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable (a : IntegralContent K) (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (c : ℕ) (hc : quarticConductorPrecision a hC hS hP ≤ c) (X Z : ℝ)

theorem rawPairHaar_integral_finite (hZ : 0 < Z) :
    (∫⁻ p, rawPairVolumeIntegrand hC X Z p ∂rawPairHaarLaw K) ≠ ⊤ := by
  let := shapeMeasure_finite (K:=K)
  let : IsProbabilityMeasure (rawPairHaarLaw K) := by unfold rawPairHaarLaw; infer_instance
  have h (p : FiniteLocalSpace K) :
      rawPairVolumeIntegrand hC X Z p ≤ volume (archShell (K:=K) Z univ) := by
    rw [rawPairVolumeIntegrand_eq,actualPairVolumeIntegrand]
    split
    · exact measure_mono (fun x hx => ⟨hx.1,hx.2.1,Set.mem_univ _⟩)
    · exact bot_le
  apply ne_of_lt
  apply (lintegral_mono h).trans_lt
  rw [lintegral_const,measure_univ,mul_one,archShell_volume _ hZ MeasurableSet.univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

def quarticConductorCumulative (y : AdelicVectors K 5) : ℝ≥0∞ :=
  ENNReal.ofReal (quarticFullVectorWeight a y) * quarticCompletedPairVolumeIntegrand hC a X Z
    (quarticNormalizeFinitePair a (quarticFinitePairMap y))

theorem quarticConductorCumulative_law (hZ : 0 < Z)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (hSt : LocalConductorStability hC) :
    let F := quarticConductorCumulative a hC X Z
    (∀ᵐ y ∂vectorLaw K 5, F y < ⊤) ∧
    Integrable (fun y => (F y).toReal) (vectorLaw K 5) ∧
    (∫ y, (F y).toReal ∂vectorLaw K 5) =
      (∏' v : FinitePrime K,quarticLocalPushforwardFactor v) * baseCovolume K *
        rawPairVolume hC X Z := by
  intro F
  let w (y : AdelicVectors K 5) := ENNReal.ofReal (quarticFullVectorWeight a y)
  let G (y : AdelicVectors K 5) := quarticCompletedPairVolumeIntegrand hC a X Z
    (quarticNormalizeFinitePair a (quarticFinitePairMap y))
  have hw : AEMeasurable w (vectorLaw K 5) := (quarticFullVectorWeight_aemeasurable a).ennreal_ofReal
  have hG : AEMeasurable G (vectorLaw K 5) :=
    ((quarticCompletedPairVolumeIntegrand_measurable hC hSt a X Z).comp
      ((quarticNormalizeFinitePair_measurable a).comp quarticFinitePairMap_measurable)).aemeasurable
  have hm : AEMeasurable F (vectorLaw K 5) := hw.mul hG
  have hi : (∫⁻ y, F y ∂vectorLaw K 5) =
      ENNReal.ofReal (∏' v : FinitePrime K,quarticLocalPushforwardFactor v) *
        ∫⁻ p, rawPairVolumeIntegrand hC X Z p ∂rawPairHaarLaw K :=
    (lintegral_withDensity_eq_lintegral_mul₀ hw hG).symm.trans
      (quarticCompletedPairVolume_finiteLaw hC hSt a hI hM X Z)
  have hf : (∫⁻ y, F y ∂vectorLaw K 5) ≠ ⊤ := by
    rw [hi]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rawPairHaar_integral_finite hC X Z hZ)
  have ht := ae_lt_top' hm hf
  refine ⟨ht,integrable_toReal_of_lintegral_ne_top hm hf,?_⟩
  rw [integral_toReal hm ht,hi,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal quarticLocalPushforwardFactor_product.2.le,
    rawPairVolume_integral hC hSt X Z hZ,mul_assoc,
    mul_div_cancel₀ _ (baseCovolume_pos (K:=K)).ne']

include hc

/-- The real-valued integral is exactly the dyadic difference of the pair
volume, with the local Euler product and the pair lattice covolume. -/
theorem quarticConductorShell_real (hZ : 0 < Z)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) :
    (∫ y, quarticFullVectorWeight a y * volume.real (quarticConductorShell a hC c X Z y)
        ∂vectorLaw K 5) =
      (∏' v : FinitePrime K,quarticLocalPushforwardFactor v) * baseCovolume K *
        (rawPairVolume hC X (2*Z) - rawPairVolume hC X Z) := by
  obtain ⟨hu,hu',hU⟩ := quarticConductorCumulative_law a hC X (2*Z) (by positivity) hI hM hS
  obtain ⟨hl,hl',hL⟩ := quarticConductorCumulative_law a hC X Z hZ hI hM hS
  rw [mul_sub,←hU,←hL,←integral_sub hu' hl']
  apply integral_congr_ae
  filter_upwards [quarticDeltaStarData.record_ae (K:=K) (by decide) (by decide),hu,hl] with y hy htop hbot
  have hwt : 0 ≤ quarticFullVectorWeight a y := by
    rw [quarticFullVectorWeight_eq_active a y hy.1 hy.2]
    exact Finset.prod_nonneg fun v _ => (quarticPlaceWeight_mem_Icc v _ _).1
  have he : ENNReal.ofReal (quarticFullVectorWeight a y) * volume (quarticConductorShell a hC c X Z y) +
      quarticConductorCumulative a hC X Z y = quarticConductorCumulative a hC X (2*Z) y := by
    rw [quarticConductorCumulative,quarticConductorCumulative,←mul_add]
    by_cases hw : quarticFullVectorWeight a y = 0
    · simp [hw]
    exact congrArg (_ * ·) (quarticConductorShell_volume a hC hS hP c hc X Z hZ y hy hw)
  have hfin := (le_self_add (a:=ENNReal.ofReal (quarticFullVectorWeight a y) *
    volume (quarticConductorShell a hC c X Z y)) (b:=quarticConductorCumulative a hC X Z y))
  have hft := (hfin.trans_lt (he.trans_lt htop)).ne
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hft hbot.ne,ENNReal.toReal_mul,ENNReal.toReal_ofReal hwt] at hr
  exact eq_sub_iff_add_eq.mpr hr

end SelmerRank.QuarticPoint
