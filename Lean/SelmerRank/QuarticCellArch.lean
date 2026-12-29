import SelmerRank.QuarticCellLabels
import SelmerRank.QuarticShellConductorCut

set_option autoImplicit false
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticPoint
variable {K : Type} [Field K] [NumberField K]
variable (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

def quarticCellCutGraph (z : (ℝ × ArchPair K) × ℝ) : Prop :=
  archSigns z.1.2 = i.2.2.1 ∧
    (cellRadialEndpoints H Γ i).1*z.1.1 ≤ archPairHeight z.1.2*archRatio z.1.2 ∧
    archPairHeight z.1.2*archRatio z.1.2 < (cellRadialEndpoints H Γ i).2*z.1.1

theorem quarticCellCutGraph_definable :
    RealExpRegion ((ℝ × ArchPair K) × ℝ) (quarticCellCutGraph H Γ i) := by
  let p : ((ℝ × ArchPair K) × ℝ) →ₗ[ℝ] ArchPair K :=
    (LinearMap.snd ℝ ℝ (ArchPair K)).comp (LinearMap.fst ℝ (ℝ × ArchPair K) ℝ)
  let t : ((ℝ × ArchPair K) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ (ArchPair K)).comp (LinearMap.fst ℝ (ℝ × ArchPair K) ℝ)
  let w := (archHeight_definable.comp p).mul (archRatio_definable.comp p)
  exact ((archSign_definable i.2.2.1).comp p).and
    ((RealExpRegion.le ((RealExpScalar.const (cellRadialEndpoints H Γ i).1).mul (.linear t)) w).and
      (RealExpRegion.lt w ((RealExpScalar.const (cellRadialEndpoints H Γ i).2).mul (.linear t))))

theorem quarticCellArchEvent_scale (X Z t : ℝ) (ht : 0 < t) :
    volume (cellArchEvent H Γ i (t*X) (t*Z)) =
      ENNReal.ofReal (t^(5/6:ℝ))*volume (cellArchEvent H Γ i X Z) := by
  have hr : 0 < t⁻¹ := inv_pos.mpr ht
  have he : radialDilation t⁻¹ ⁻¹' cellArchEvent H Γ i X Z =
      cellArchEvent H Γ i (t*X) (t*Z) := by
    ext p
    simp only [mem_preimage,cellArchEvent,mem_ofPred_eq,radialDilation_domain _ hr,
      radialDilation_height _ hr,radialDilation_ratio _ hr,archSigns_radial _ _ hr]
    have hd : t⁻¹ * archPairHeight p < Z ↔ archPairHeight p < t*Z := by
      rw [← div_eq_inv_mul, div_lt_iff₀ ht, mul_comm Z t]
    have hw : t⁻¹ * archPairHeight p * archRatio p / (X*recordQuotientNorm i.1) =
        archPairHeight p * archRatio p / (t*X*recordQuotientNorm i.1) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hd, hw]
  have hm : MeasurableSet (cellArchEvent H Γ i X Z) := by
    rw [show cellArchEvent H Γ i X Z =
      {p : ArchPair K | archDomain p} ∩ {p | archPairHeight p < Z} ∩ {p | archSigns p = i.2.2.1} ∩
        (fun p => archPairHeight p * archRatio p / (X*recordQuotientNorm i.1)) ⁻¹'
          radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2 by
      ext p; simp [cellArchEvent]; tauto]
    rw [(cellRadialEndpoints_spec H Γ i).2.2.2]
    exact (((archDomain_measurable.inter
      (measurableSet_lt archPairHeight_continuous.measurable measurable_const)).inter
        (archSigns_measurable _)).inter
          (((archPairHeight_continuous.measurable.mul archRatio_measurable).div_const _)
            measurableSet_Ico))
  rw [← he, ← Measure.map_apply (radialDilation_measurable _) hm,
    radialDilation_volume _ hr, Measure.smul_apply, smul_eq_mul,
    Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg]

end SelmerRank.QuarticPoint
