import SelmerRank.ArchCoordinates

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped NumberField Classical ENNReal nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem archConductorCut_measurable (Z W : ℝ) :
    MeasurableSet (archConductorCut (K := K) Z W) :=
  archDomain_measurable.inter ((measurableSet_lt archPairHeight_continuous.measurable measurable_const).inter
    (measurableSet_lt (archPairHeight_continuous.measurable.mul archRatio_measurable) measurable_const))

theorem archConductorCut_finite (Z W : ℝ) (hZ : 0 < Z) :
    volume (archConductorCut (K := K) Z W) < ∞ := by
  let := shapeMeasure_finite (K := K)
  have h : archConductorCut (K := K) Z W ⊆ archShell Z univ := fun p hp => ⟨hp.1,hp.2.1,mem_univ _⟩
  apply (measure_mono h).trans_lt
  rw [archShell_volume Z hZ MeasurableSet.univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem archConductorCut_scale (Z W t : ℝ) (ht : 0 < t) :
    volume (archConductorCut (K := K) (t*Z) (t*W)) =
      ENNReal.ofReal (t^(5/6:ℝ))*volume (archConductorCut (K := K) Z W) := by
  have he : radialDilation t⁻¹ ⁻¹' archConductorCut Z W =
      archConductorCut (K := K) (t*Z) (t*W) := by
    ext p
    simp only [mem_preimage,archConductorCut,mem_ofPred_eq,
      radialDilation_domain _ (inv_pos.mpr ht),radialDilation_height _ (inv_pos.mpr ht),
      radialDilation_ratio _ (inv_pos.mpr ht)]
    rw [mul_assoc,← div_eq_inv_mul,← div_eq_inv_mul,div_lt_iff₀ ht,div_lt_iff₀ ht]
    simp [mul_comm]
  rw [← he,← Measure.map_apply (radialDilation_measurable _) (archConductorCut_measurable Z W),
    radialDilation_volume _ (inv_pos.mpr ht),Measure.smul_apply,smul_eq_mul,
    Real.inv_rpow ht.le,← Real.rpow_neg ht.le,neg_neg]

theorem archVolume_normalization (a m : IntegralContent K) (Z W : ℝ) :
    (volume.real (archConductorCut (K := K) ((excessNorm a)^12*Z) ((excessNorm a)^12*W))) /
      ZLattice.covolume (coordinateLattice a m) =
      volume.real (archConductorCut (K := K) Z W) /
        ((excessNorm m)^2*(ZLattice.covolume (mixedEmbedding.integerLattice K))^2) := by
  have ha : 0 < excessNorm a := zero_lt_one.trans_le (excessNorm_one_le a)
  have hm : 0 < excessNorm m := zero_lt_one.trans_le (excessNorm_one_le m)
  have hv := integerLattice_covolume_pos (K := K)
  rw [Measure.real_def,archConductorCut_scale Z W _ (pow_pos ha _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (pow_pos ha 12).le _),
    ← Real.rpow_natCast_mul ha.le]
  push_cast
  rw [show (12:ℝ)*(5/6) = 10 by norm_num,Real.rpow_ofNat,
    coordinateLattice_covolume,Measure.real_def]
  field_simp [ha.ne',hm.ne',hv.ne']

end SelmerRank
