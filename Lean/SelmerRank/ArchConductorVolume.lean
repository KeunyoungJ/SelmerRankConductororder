import SelmerRank.ArchRadialLaw

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem shapeMeasure_ae_regular : ∀ᵐ p ∂shapeMeasure K, archRegular p := by
  rw [shapeMeasure,ae_map_iff archShape_measurable.aemeasurable archRegular_measurable]
  filter_upwards [ae_restrict_mem (archShell_measurable (K := K) 1 MeasurableSet.univ)] with p hp
  exact (radialDilation_regular _ (inv_pos.mpr (archPairHeight_pos p hp.1.1)) p).mpr hp.1.1

def archMoment (K : Type) [Field K] [NumberField K] (σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal ((archRatio p)^(-σ)) ∂shapeMeasure K

theorem archMoment_finite {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    archMoment K σ < ∞ := shapeMeasure_negativeMoment σ hσ hσ'

theorem archMoment_positive (σ : ℝ) : 0 < archMoment K σ := by
  have hμ := shapeMeasure_positive (K := K)
  have hmeas : Measurable (fun p : ArchPair K => ENNReal.ofReal ((archRatio p)^(-σ))) :=
    (archRatio_measurable.pow_const _).ennreal_ofReal
  by_contra! hn
  have hz : archMoment K σ = 0 := le_antisymm hn bot_le
  have ha := (lintegral_eq_zero_iff hmeas).mp hz
  have hf : ∀ᵐ p ∂shapeMeasure K, False := by
    filter_upwards [shapeMeasure_ae_regular (K := K),ha] with p hp hz
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (archRatio_pos p hp) _)).ne' hz
  exact hμ.ne' (by simpa using (ae_iff.mp hf))

def archConductorCut (Z W : ℝ) : Set (ArchPair K) :=
  {p | archDomain p ∧ archPairHeight p < Z ∧ archPairHeight p * archRatio p < W}

theorem archConductorCut_volume (Z W : ℝ) (hZ : 0 < Z) :
    volume (archConductorCut (K := K) Z W) =
      ∫⁻ q, ENNReal.ofReal ((max 0 (min Z (W/archRatio q)))^(5/6:ℝ)) ∂shapeMeasure K := by
  rw [← archVariable_volume (K := K) Z hZ (fun q => W/archRatio q) (measurable_const.div archRatio_measurable)]
  congr 1
  ext p
  simp only [archConductorCut,mem_ofPred_eq]
  constructor
  · rintro ⟨hp,hH,hN⟩
    refine ⟨hp,hH,?_⟩
    rw [archShape_ratio p hp.1,lt_div_iff₀ (archRatio_pos p hp.1)]
    exact hN
  · rintro ⟨hp,hH,hN⟩
    rw [archShape_ratio p hp.1,lt_div_iff₀ (archRatio_pos p hp.1)] at hN
    exact ⟨hp,hH,hN⟩

theorem archConductorFull_integral (W : ℝ) (hW : 0 < W) (σ : ℝ) :
    (∫⁻ q, ENNReal.ofReal ((W/archRatio q)^σ) ∂shapeMeasure K) =
      ENNReal.ofReal (W^σ)*archMoment K σ := by
  unfold archMoment
  rw [← lintegral_const_mul'' _ ((archRatio_measurable.pow_const _).ennreal_ofReal.aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [shapeMeasure_ae_regular (K := K)] with q hq
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hW.le _),Real.div_rpow hW.le (archRatio_pos q hq).le,
    Real.rpow_neg (archRatio_pos q hq).le,div_eq_mul_inv]

theorem cutoff_power_error {α σ Z W : ℝ} (_hα : 0 < α) (hσ : α ≤ σ)
    (hZ : 0 < Z) (hW : 0 < W) :
    W^α ≤ (min Z W)^α + Z^(α-σ)*W^σ := by
  by_cases h : W ≤ Z
  · rw [min_eq_right h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_left (le_of_not_ge h)]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ Z^α))
    have hp : Z^(σ-α) ≤ W^(σ-α) := Real.rpow_le_rpow hZ.le (le_of_not_ge h) (sub_nonneg.mpr hσ)
    rw [show α-σ = -(σ-α) by ring,Real.rpow_neg hZ.le,← div_eq_inv_mul,le_div_iff₀ (Real.rpow_pos_of_pos hZ _)]
    calc
      _ ≤ W^α*W^(σ-α) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = W^σ := by rw [← Real.rpow_add hW]; ring_nf

theorem archConductorCut_le_full (Z W : ℝ) (hZ : 0 < Z) (hW : 0 < W) :
    volume (archConductorCut (K := K) Z W) ≤ ENNReal.ofReal (W^(5/6:ℝ))*archMoment K (5/6) := by
  rw [archConductorCut_volume Z W hZ,← archConductorFull_integral W hW]
  apply lintegral_mono_ae
  filter_upwards [shapeMeasure_ae_regular (K := K)] with q hq
  have hw := div_pos hW (archRatio_pos q hq)
  rw [max_eq_right (le_min hZ.le hw.le)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min hZ.le hw.le) (min_le_right _ _) (by norm_num))

theorem archConductorCut_full_error (Z W σ : ℝ) (hZ : 0 < Z) (hW : 0 < W) (hσ : (5/6:ℝ) ≤ σ) :
    ENNReal.ofReal (W^(5/6:ℝ))*archMoment K (5/6) ≤
      volume (archConductorCut (K := K) Z W) + ENNReal.ofReal (Z^(5/6-σ)*W^σ)*archMoment K σ := by
  rw [archConductorCut_volume Z W hZ,← archConductorFull_integral W hW,
    ENNReal.ofReal_mul (Real.rpow_nonneg hZ.le _),mul_assoc,← archConductorFull_integral W hW]
  have hM : Measurable (fun q : ArchPair K => ENNReal.ofReal ((max 0 (min Z (W/archRatio q)))^(5/6:ℝ))) :=
    (measurable_const.max (measurable_const.min (measurable_const.div archRatio_measurable))).pow_const _ |>.ennreal_ofReal
  have hM' : Measurable (fun q : ArchPair K => ENNReal.ofReal ((W/archRatio q)^σ)) :=
    ((measurable_const.div archRatio_measurable).pow_const _).ennreal_ofReal
  rw [← lintegral_const_mul'' _ hM'.aemeasurable,← lintegral_add_left hM]
  apply lintegral_mono_ae
  filter_upwards [shapeMeasure_ae_regular (K := K)] with q hq
  have hw := div_pos hW (archRatio_pos q hq)
  rw [max_eq_right (le_min hZ.le hw.le),← ENNReal.ofReal_mul (Real.rpow_nonneg hZ.le _),← ENNReal.ofReal_add
    (Real.rpow_nonneg (le_min hZ.le hw.le) _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (cutoff_power_error (by norm_num) hσ hZ hw)

end SelmerRank
