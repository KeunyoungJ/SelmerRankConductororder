import SelmerRank.ArchSignedCut
import SelmerRank.RawIndexDiscrepancy

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem archSignedCut_measurable (Z W : ℝ) (s : RealPlaces K → Bool) :
    MeasurableSet (archSignedCut Z W s) :=
  (archConductorCut_measurable Z W).inter (archSigns_measurable s)

theorem archSignedCut_scale (Z W t : ℝ) (ht : 0 < t) (s : RealPlaces K → Bool) :
    volume (archSignedCut (t*Z) (t*W) s) = ENNReal.ofReal (t^(5/6:ℝ))*volume (archSignedCut Z W s) := by
  have he : radialDilation t⁻¹ ⁻¹' archSignedCut Z W s = archSignedCut (t*Z) (t*W) s := by
    ext p
    simp only [mem_preimage,archSignedCut,mem_inter_iff,archConductorCut,mem_ofPred_eq,
      radialDilation_domain _ (inv_pos.mpr ht),radialDilation_height _ (inv_pos.mpr ht),
      radialDilation_ratio _ (inv_pos.mpr ht),archSigns_radial _ _ (inv_pos.mpr ht)]
    rw [mul_assoc,← div_eq_inv_mul,← div_eq_inv_mul,div_lt_iff₀ ht,div_lt_iff₀ ht]
    simp [mul_comm]
  rw [← he,← Measure.map_apply (radialDilation_measurable _) (archSignedCut_measurable Z W s),
    radialDilation_volume _ (inv_pos.mpr ht),Measure.smul_apply,smul_eq_mul,
    Real.inv_rpow ht.le,← Real.rpow_neg ht.le,neg_neg]

theorem archSignedVolume_normalization (a m : IntegralContent K) (Z W : ℝ) (s : RealPlaces K → Bool) :
    volume.real (archSignedCut ((excessNorm a)^12*Z) ((excessNorm a)^12*W) s) /
      ZLattice.covolume (coordinateLattice a m) =
      volume.real (archSignedCut Z W s)/((excessNorm m)^2*baseCovolume K) := by
  have ha : 0 < excessNorm a := zero_lt_one.trans_le (excessNorm_one_le a)
  have hm : 0 < excessNorm m := zero_lt_one.trans_le (excessNorm_one_le m)
  have hv := integerLattice_covolume_pos (K := K)
  rw [Measure.real_def,archSignedCut_scale Z W _ (pow_pos ha _) s,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (pow_pos ha 12).le _),← Real.rpow_natCast_mul ha.le]
  push_cast
  rw [show (12:ℝ)*(5/6) = 10 by norm_num,Real.rpow_ofNat,coordinateLattice_covolume,Measure.real_def,baseCovolume]
  field_simp [ha.ne',hm.ne',hv.ne']

theorem archSignedCut_volume (Z W : ℝ) (hZ : 0 < Z) (s : RealPlaces K → Bool) :
    volume (archSignedCut Z W s) =
      ∫⁻ q in {p | archSigns p = s}, ENNReal.ofReal ((max 0 (min Z (W/archRatio q)))^(5/6:ℝ)) ∂shapeMeasure K := by
  let A : Set (ArchPair K) := {p | archSigns p = s}
  let T : ArchPair K → ℝ := A.indicator (fun q => W/archRatio q)
  have hT : Measurable T := (measurable_const.div archRatio_measurable).indicator (archSigns_measurable s)
  have he : archSignedCut Z W s =
      {p : ArchPair K | archDomain p ∧ archPairHeight p < Z ∧ archPairHeight p < T (archShape p)} := by
    ext p
    constructor
    · rintro ⟨⟨hp,hH,hW⟩,hs⟩
      refine ⟨hp,hH,?_⟩
      rw [show T = A.indicator (fun q => W/archRatio q) from rfl,indicator_of_mem (show archShape p ∈ A from (archSigns_shape p hp.1).trans hs),
        archShape_ratio p hp.1,lt_div_iff₀ (archRatio_pos p hp.1)]
      exact hW
    · rintro ⟨hp,hH,hT⟩
      have hs : archShape p ∈ A := by
        by_contra hn
        rw [show T = A.indicator (fun q => W/archRatio q) from rfl,indicator_of_notMem hn] at hT
        exact (not_lt_of_ge (archPairHeight_nonneg p)) hT
      refine ⟨⟨hp,hH,?_⟩,(archSigns_shape p hp.1).symm.trans hs⟩
      rw [show T = A.indicator (fun q => W/archRatio q) from rfl,indicator_of_mem hs,archShape_ratio p hp.1,lt_div_iff₀ (archRatio_pos p hp.1)] at hT
      exact hT
  rw [he,archVariable_volume Z hZ T hT]
  rw [← lintegral_indicator (archSigns_measurable s)]
  apply lintegral_congr
  intro q
  by_cases hq : q ∈ A
  · rw [show T = A.indicator (fun q => W/archRatio q) from rfl,indicator_of_mem hq,indicator_of_mem hq]
  · rw [show T = A.indicator (fun q => W/archRatio q) from rfl,indicator_of_notMem hq,indicator_of_notMem hq,min_eq_right hZ.le,max_self,
      Real.zero_rpow (by norm_num),ENNReal.ofReal_zero]

def signedShapeMoment (s : RealPlaces K → Bool) : ℝ≥0∞ :=
  ∫⁻ q in {p | archSigns p = s}, ENNReal.ofReal ((archRatio q)^(-(5/6:ℝ))) ∂shapeMeasure K

theorem signedShapeMoment_finite (s : RealPlaces K → Bool) : signedShapeMoment s < ∞ := by
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
    (archMoment_finite (K:=K) (by norm_num : (0:ℝ)<5/6) (by norm_num))

theorem weightedShapeLaw_sign (s : RealPlaces K → Bool) :
    weightedShapeLaw K {p | archSigns p = s} = (archMoment K (5/6))⁻¹*signedShapeMoment s := by
  rw [weightedShapeLaw,Measure.smul_apply,smul_eq_mul,withDensity_apply _ (archSigns_measurable s)]
  rfl

theorem archSignedCut_limit (W : ℝ) (hW : 0 < W) (s : RealPlaces K → Bool) :
    Filter.Tendsto (fun Z : ℝ => volume.real (archSignedCut Z W s)) Filter.atTop
      (𝓝 (W^(5/6:ℝ)*(signedShapeMoment s).toReal)) := by
  let μ := (shapeMeasure K).restrict {p | archSigns p = s}
  let α : ℝ := 5/6
  let f : ArchPair K → ℝ≥0∞ := fun q => ENNReal.ofReal ((W/archRatio q)^α)
  have hreg : ∀ᵐ q ∂μ, archRegular q :=
    ae_mono Measure.restrict_le_self (shapeMeasure_ae_regular (K:=K))
  have hmeas : Measurable f := ((measurable_const.div archRatio_measurable).pow_const _).ennreal_ofReal
  have hfull : ∫⁻ q, f q ∂μ = ENNReal.ofReal (W^α)*signedShapeMoment s := by
    unfold signedShapeMoment
    rw [← lintegral_const_mul'' _ ((archRatio_measurable.pow_const _).ennreal_ofReal.aemeasurable)]
    apply lintegral_congr_ae
    filter_upwards [hreg] with q hq
    rw [show f q = ENNReal.ofReal ((W/archRatio q)^α) from rfl,← ENNReal.ofReal_mul (Real.rpow_nonneg hW.le _),Real.div_rpow hW.le (archRatio_pos q hq).le,
      Real.rpow_neg (archRatio_pos q hq).le,div_eq_mul_inv]
  have hf : (∫⁻ q, f q ∂μ) ≠ ∞ := by
    rw [hfull]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (signedShapeMoment_finite s)).ne
  have hlim : Filter.Tendsto (fun Z : ℝ => ∫⁻ q, ENNReal.ofReal ((max 0 (min Z (W/archRatio q)))^α) ∂μ)
      Filter.atTop (𝓝 (∫⁻ q, f q ∂μ)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence' f
    · filter_upwards with Z
      exact (measurable_const.max (measurable_const.min (measurable_const.div archRatio_measurable))).pow_const _ |>.ennreal_ofReal |>.aemeasurable
    · filter_upwards with Z
      filter_upwards [hreg] with q hq
      have hq0 := div_pos hW (archRatio_pos q hq)
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow (le_max_left _ _) (max_le hq0.le (min_le_right _ _)) (by norm_num [α])
    · exact hf
    · filter_upwards [hreg] with q hq
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop (W/archRatio q)] with Z hZ
      rw [min_eq_right hZ,max_eq_right (div_pos hW (archRatio_pos q hq)).le]
  have ht := (ENNReal.continuousAt_toReal hf).tendsto.comp hlim
  rw [hfull,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hW.le _)] at ht
  apply ht.congr'
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with Z hZ
  rw [Measure.real_def,archSignedCut_volume Z W hZ s]
  rfl

end SelmerRank
