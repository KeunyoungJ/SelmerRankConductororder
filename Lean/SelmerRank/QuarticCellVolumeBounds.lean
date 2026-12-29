import SelmerRank.QuarticShellAggregation
import SelmerRank.CellHaarIntegral

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticComparison
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

def cellShellVolume (X Z : ℝ) : ℝ :=
  cellPairVolume R H Γ i X (2*Z) - cellPairVolume R H Γ i X Z

theorem cellShellVolume_abs_le (hR : LocalRootStability R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Z : ℝ, 0 < X → 0 < Z →
      |cellShellVolume R H Γ i X Z| ≤ B * Z^(5/6:ℝ) := by
  let B := (shapeMeasure K Set.univ).toReal / baseCovolume K
  have hB : 0 ≤ B := div_nonneg ENNReal.toReal_nonneg (baseCovolume_pos (K := K)).le
  let := shapeMeasure_finite (K := K)
  let : IsProbabilityMeasure (rawPairHaarLaw K) := by unfold rawPairHaarLaw; infer_instance
  have h (X Z : ℝ) (hX : 0 < X) (hZ : 0 < Z) :
      |cellPairVolume R H Γ i X Z| ≤ B * Z^(5/6:ℝ) := by
    have hs : cellArchEvent H Γ i X Z ⊆ archShell Z univ :=
      fun p hp => ⟨hp.1,hp.2.1,mem_univ _⟩
    have ht : volume (archShell (K := K) Z univ) ≠ ⊤ := by
      rw [archShell_volume Z hZ MeasurableSet.univ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hb := ENNReal.toReal_mono ht (measure_mono (μ := volume) hs)
    rw [archShell_volume Z hZ MeasurableSet.univ,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hZ.le _)] at hb
    rw [cellPairVolume_product_measure R H hR Γ i X Z hX hZ,
      Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (baseCovolume_pos (K := K)).le),show B * Z^(5/6:ℝ) =
        (Z^(5/6:ℝ)*(shapeMeasure K Set.univ).toReal)/baseCovolume K by simp only [B]; ring]
    apply div_le_div_of_nonneg_right _ (baseCovolume_pos (K := K)).le
    refine (mul_le_of_le_one_right ENNReal.toReal_nonneg ?_).trans hb
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using
      (MeasureTheory.prob_le_one : rawPairHaarLaw K (cellFiniteEvent R H Γ i) ≤ 1))
  refine ⟨B*(2^(5/6:ℝ)+1), mul_nonneg hB (by positivity), ?_⟩
  intro X Z hX hZ
  refine (abs_sub _ _).trans ((add_le_add (h X (2*Z) hX (by positivity))
    (h X Z hX hZ)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hZ.le]
  ring

def rawCellSample (a : IntegralContent K) (X Z : ℝ) : ℝ :=
  ∑ p ∈ exactRawSample hC a X Z, ind (actualCellInside R H Γ i X (pairClass p))

theorem rawCellSample_shell_saving (hR : LocalRootStability R) (hBW : BarroeroWidmerInput)
    (hA : OpenAITheoremAForFixedExtension K) (a : IntegralContent K) :
    UniformShellSaving (fun X Z => rawCellSample R H Γ i a X (2*Z) - rawCellSample R H Γ i a X Z -
      cellShellVolume R H Γ i X Z) := by
  obtain ⟨B, hB, h⟩ := exactRawCell_uniform_volume R H hR Γ i hBW hA a
  let b := (5/6:ℝ) - sieveEta K / 104
  refine ⟨b, B*(2^b+1), 2, ?_, ?_, by positivity, le_rfl, ?_⟩
  · dsimp [b]
    linarith [sieveEta_le (K := K)]
  · dsimp [b]
    linarith [sieveEta_pos (K := K)]
  intro X Z hX hZ
  dsimp only [rawCellSample,cellShellVolume]
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (h X (2*Z) hX (by linarith)) (h X Z hX (by linarith))).trans_eq ?_)
  change B*(2*Z)^b+B*Z^b = B*(2^b+1)*Z^b
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ Z)]
  ring

end SelmerRank.QuarticComparison
