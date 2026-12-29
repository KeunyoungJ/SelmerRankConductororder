import SelmerRank.HigherNormalizedProduct

/-! The primitive-pair shell is a nonnegative test. Its mass is
computed before applying the upper comparison for the vector law. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open QuarticPoint QuarticComparison QuarticArchChart
variable {K : Type} [Field K] [NumberField K]
    (a : IntegralContent K) (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (X Z : ℝ)

def shellIntegrand (x : QuarticFinitePairSpace K) :=
  quarticCompletedPairVolumeIntegrand hC a X (2*Z) x -
    quarticCompletedPairVolumeIntegrand hC a X Z x

include hS in
theorem shell_measurable : Measurable (shellIntegrand a hC X Z) :=
  (quarticCompletedPairVolumeIntegrand_measurable hC hS a X (2*Z)).sub
    (quarticCompletedPairVolumeIntegrand_measurable hC hS a X Z)

theorem cumulative_mono (hZ : 0 < Z) (x : QuarticFinitePairSpace K) :
    quarticCompletedPairVolumeIntegrand hC a X Z x ≤
      quarticCompletedPairVolumeIntegrand hC a X (2*Z) x := by
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hx : x ∈ quarticCompletedIndexEvent hC i
  · rw [indicator_of_mem hx,indicator_of_mem hx,←quarticConductorShell_add a Z hZ]
    exact le_add_left le_rfl
  · rw [indicator_of_notMem hx,indicator_of_notMem hx]

theorem shell_value (hZ : 0 < Z) (y : FiniteLocalSpace K)
    (i : PositiveSieveIndex K) (hi : y ∈ quotientIndexEvent hC i) :
    shellIntegrand a hC X Z (quarticFinitePairCast y) =
      volume (shellBase quarticConductorCutGraph a Z ((excessNorm a)^12 * (X * positiveQuotientNorm i))) := by
  rw [shellIntegrand,quarticCompletedPairVolumeIntegrand_index a hC X Z y i hi,
    quarticCompletedPairVolumeIntegrand_index a hC X (2*Z) y i hi,←quarticConductorShell_add a Z hZ]
  have ha : 0 < excessNorm a := zero_lt_one.trans_le (excessNorm_one_le a)
  exact ENNReal.add_sub_cancel_right (archConductorCut_finite _ _ (by positivity)).ne

include hS in
theorem cumulative_integral :
    (∫⁻ z, quarticCompletedPairVolumeIntegrand hC a X Z z ∂primitiveMeasure K) =
      ENNReal.ofReal ((excessNorm a)^10) * ∫⁻ p, rawPairVolumeIntegrand hC X Z p ∂rawPairHaarLaw K := by
  let := finitePrime_countable (K:=K)
  have hG : MeasurableSet (Set.univ.pi (fun v : FinitePrime K => localGoodPair v)) :=
    MeasurableSet.univ_pi localGoodPair_measurable
  rw [primitiveMeasure,lintegral_map (quarticCompletedPairVolumeIntegrand_measurable hC hS a X Z)
    quarticFinitePairCast_measurable]
  simp_rw [quarticCompletedPairVolumeIntegrand_cast]
  rw [lintegral_const_mul'' _ (actualPairVolumeIntegrand_measurable hC hS X Z |>.aemeasurable.congr
    (Filter.Eventually.of_forall fun x => (rawPairVolumeIntegrand_eq hC X Z x).symm)),
    ←lintegral_indicator hG,rawPairVolumeIntegrand_restrict_good]


include hS in
theorem shell_integral_real (hZ : 0 < Z) :
    (∫⁻ z, shellIntegrand a hC X Z z ∂primitiveMeasure K).toReal =
      (excessNorm a)^10 * baseCovolume K * rawShellVolume hC X Z := by
  have hZ' : 0 < 2*Z := by positivity
  have hfin (t : ℝ) (ht : 0 < t) :
      (∫⁻ z, quarticCompletedPairVolumeIntegrand hC a X t z ∂primitiveMeasure K) ≠ ⊤ := by
    rw [cumulative_integral a hC hS X t]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rawPairHaar_integral_finite hC X t ht)
  have hle := lintegral_mono (μ:=primitiveMeasure K) (cumulative_mono a hC X Z hZ)
  unfold shellIntegrand rawShellVolume
  rw [lintegral_sub (quarticCompletedPairVolumeIntegrand_measurable hC hS a X Z)
    (hfin _ hZ) (Filter.Eventually.of_forall (cumulative_mono a hC X Z hZ)),
    ENNReal.toReal_sub_of_le hle (hfin _ hZ'),
    cumulative_integral a hC hS X Z,cumulative_integral a hC hS X (2*Z),
    rawPairVolume_integral hC hS X (2*Z) hZ',rawPairVolume_integral hC hS X Z hZ,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by
      exact pow_nonneg (zero_le_one.trans (excessNorm_one_le a)) _)]
  have h := baseCovolume_pos (K:=K)
  field_simp

include hS in
theorem shell_integral (hZ : 0 < Z) :
    (∫⁻ z, shellIntegrand a hC X Z z ∂primitiveMeasure K) =
      ENNReal.ofReal ((excessNorm a)^10 * baseCovolume K * rawShellVolume hC X Z) := by
  have hZ' : 0 < 2*Z := by positivity
  have hfin (t : ℝ) (ht : 0 < t) :
      (∫⁻ z, quarticCompletedPairVolumeIntegrand hC a X t z ∂primitiveMeasure K) ≠ ⊤ := by
    rw [cumulative_integral a hC hS X t]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rawPairHaar_integral_finite hC X t ht)
  have hne : (∫⁻ z, shellIntegrand a hC X Z z ∂primitiveMeasure K) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin _ hZ') (lintegral_mono (fun z => tsub_le_self))
  rw [← ENNReal.ofReal_toReal hne, shell_integral_real a hC hS X Z hZ]

end SelmerRank.HigherRecord
