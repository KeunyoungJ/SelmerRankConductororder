import SelmerRank.QuarticCellArch
import SelmerRank.QuarticArchShellVolume

set_option autoImplicit false
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticPoint
open QuarticArchChart
variable {K : Type} [Field K] [NumberField K]
variable (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

theorem quarticCellArchShell_sdiff (a : IntegralContent K) (X Z : ℝ) (hX : 0 < X) :
    shellBase (quarticCellCutGraph H Γ i) a Z ((excessNorm a)^12*(X*recordQuotientNorm i.1)) =
      cellArchEvent H Γ i ((excessNorm a)^12*X) ((excessNorm a)^12*(2*Z)) \
        cellArchEvent H Γ i ((excessNorm a)^12*X) ((excessNorm a)^12*Z) := by
  have hX' : 0 < (excessNorm a)^12*X :=
    mul_pos (pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) _) hX
  have hW : 0 < (excessNorm a)^12*(X*recordQuotientNorm i.1) := by
    rw [← mul_assoc]
    exact mul_pos hX' (recordQuotientNorm_pos i.1)
  ext p
  simp only [shellBase, mem_ofPred_eq, quarticShellSlice, quarticCellCutGraph, exists_const,
    mem_sdiff, cellArchEvent, (cellRadialEndpoints_spec H Γ i).2.2.2, mem_Ico,
    mul_assoc, le_div_iff₀ hW, div_lt_iff₀ hW]
  constructor
  · rintro ⟨⟨hd,hl,hu⟩,hs,hlw,huw⟩
    exact ⟨⟨hd,hu,hs,hlw,huw⟩,fun h => (not_lt_of_ge hl) h.2.1⟩
  · rintro ⟨⟨hd,hu,hs,hlw,huw⟩,hn⟩
    exact ⟨⟨hd,not_lt.mp (fun h => hn ⟨hd,h,hs,hlw,huw⟩),hu⟩,hs,hlw,huw⟩

theorem quarticCellArchShell_volume (a : IntegralContent K) (X Z : ℝ) (hX : 0 < X) (hZ : 0 < Z) :
    volume.real (shellBase (quarticCellCutGraph H Γ i) a Z
      ((excessNorm a)^12*(X*recordQuotientNorm i.1))) =
      (excessNorm a)^10 *
        (volume.real (cellArchEvent H Γ i X (2*Z)) - volume.real (cellArchEvent H Γ i X Z)) := by
  let t := (excessNorm a)^12
  have hn := zero_lt_one.trans_le (excessNorm_one_le a)
  have ht : 0 < t := pow_pos hn _
  have hT : 0 < t*X := mul_pos ht hX
  have hlow : cellArchEvent H Γ i (t*X) (t*Z) ⊆ cellArchEvent H Γ i (t*X) (t*(2*Z)) := by
    rintro p ⟨hp,hz,hs,hw⟩
    exact ⟨hp,hz.trans (mul_lt_mul_of_pos_left (by linarith) ht),hs,hw⟩
  have hm : MeasurableSet (cellArchEvent H Γ i (t*X) (t*Z)) := by
    rw [cellArchEvent_eq H Γ i _ _ hT]
    exact (archSignedCut_measurable _ _ _).diff (archSignedCut_measurable _ _ _)
  have hf : volume (cellArchEvent H Γ i (t*X) (t*(2*Z))) ≠ ⊤ := by
    rw [cellArchEvent_eq H Γ i _ _ hT]
    exact ne_top_of_le_ne_top (archConductorCut_finite _ _ (by positivity)).ne
      (measure_mono (Set.sdiff_subset.trans Set.inter_subset_left))
  rw [quarticCellArchShell_sdiff H Γ i a X Z hX,
    measureReal_sdiff hlow hm hf]
  simp only [Measure.real_def, quarticCellArchEvent_scale H Γ i X _ _ ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]
  have he : t^(5/6:ℝ) = (excessNorm a)^10 := by
    dsimp only [t]
    rw [← Real.rpow_natCast_mul hn.le]
    norm_num [Real.rpow_ofNat]
  rw [he, mul_sub]

end SelmerRank.QuarticPoint
