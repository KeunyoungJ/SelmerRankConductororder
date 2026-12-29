import SelmerRank.HigherPrimitiveWitness
import SelmerRank.QuarticCellHaarMain
import SelmerRank.QuarticCellVolumeBounds

/-! Primitive-pair mass of the fixed-cell shell, including
the case of an empty local event. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open QuarticPoint QuarticComparison QuarticArchChart
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R) (a : IntegralContent K) (X Z : ℝ)

def cellIntegrand (z : QuarticFinitePairSpace K) :=
  (quarticCompletedCellEvent R H Γ i).indicator
    (fun _ => ENNReal.ofReal (volume.real (shellBase (quarticCellCutGraph H Γ i) a Z
      (quarticCellParameter H Γ i a X)))) z

include hR in
theorem cell_measurable : Measurable (cellIntegrand R H Γ i a X Z) :=
  measurable_const.indicator (quarticCompletedCellEvent_measurable R H Γ i hR)

include hR in
theorem cell_mass :
    primitiveMeasure K (quarticCompletedCellEvent R H Γ i) =
      rawPairHaarLaw K (cellFiniteEvent R H Γ i) := by
  have hE := quarticCompletedCellEvent_measurable R H Γ i hR
  have hs : cellFiniteEvent R H Γ i ⊆ Set.univ.pi (fun v => localGoodPair v) :=
    fun _ hx v hv => (hx v hv).1
  rw [primitiveMeasure,Measure.map_apply quarticFinitePairCast_measurable hE,
    quarticCompletedCellEvent_preimage R H Γ i,
    Measure.restrict_apply (quarticCompletedCellEvent_preimage R H Γ i ▸ hE.preimage
      quarticFinitePairCast_measurable), inter_eq_left.mpr hs]

include hR in
theorem cell_integral (hX : 0 < X) (hZ : 0 < Z) :
    (∫⁻ z, cellIntegrand R H Γ i a X Z z ∂primitiveMeasure K) =
      ENNReal.ofReal ((excessNorm a)^10 * baseCovolume K * cellShellVolume R H Γ i X Z) := by
  let : IsProbabilityMeasure (rawPairHaarLaw K) := by unfold rawPairHaarLaw; infer_instance
  unfold cellIntegrand
  rw [lintegral_indicator (quarticCompletedCellEvent_measurable R H Γ i hR),
    lintegral_const,Measure.restrict_apply_univ,cell_mass R H Γ i hR]
  rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  congr 1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal measureReal_nonneg]
  change volume.real (shellBase (quarticCellCutGraph H Γ i) a Z
    ((excessNorm a)^12*(X*recordQuotientNorm i.1))) * (rawPairHaarLaw K).real (cellFiniteEvent R H Γ i) = _
  rw [quarticCellArchShell_volume H Γ i a X Z hX hZ,cellShellVolume,
    cellPairVolume_product_measure R H hR Γ i X (2*Z) hX (by positivity),
    cellPairVolume_product_measure R H hR Γ i X Z hX hZ]
  simp only [Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul]
  have h := baseCovolume_pos (K:=K)
  field_simp

end SelmerRank.HigherRecord
