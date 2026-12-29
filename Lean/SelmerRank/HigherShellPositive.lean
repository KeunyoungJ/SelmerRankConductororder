import SelmerRank.HigherShellTransfer

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherLocalComparison QuarticPoint QuarticArchChart
open CubicWeilUnfold QuarticComparison
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)

theorem raw_shell_nonneg (hS : LocalConductorStability hC) (X Z : ℝ) (hz : 0 < Z) :
    0 ≤ rawShellVolume hC X Z := by
  let a := chosenContent (1 : ClassGroup (𝓞 K))
  have h := shell_integral_real a hC hS X Z hz
  have ha := zero_lt_one.trans_le (excessNorm_one_le a)
  have hb := baseCovolume_pos (K:=K)
  exact nonneg_of_mul_nonneg_right (h ▸ ENNReal.toReal_nonneg) (by positivity)

theorem cell_shell_nonneg (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (X Z : ℝ) (hx : 0 < X) (hz : 0 < Z) :
    0 ≤ cellShellVolume R H Γ i X Z := by
  let a := chosenContent (1 : ClassGroup (𝓞 K))
  have h := cell_integral_real a hC X Z R H Γ i hR hx hz
  have ha := zero_lt_one.trans_le (excessNorm_one_le a)
  have hb := baseCovolume_pos (K:=K)
  exact nonneg_of_mul_nonneg_right (h ▸ ENNReal.toReal_nonneg) (by positivity)

end SelmerRank.HigherRecord
