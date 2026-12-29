import SelmerRank.AbsoluteRankParity
import SelmerRank.ShellCalibrationTransfer

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (hMW : MordellWeilInput K)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hG hf hGood hKT hMW in
theorem actualRankGoal_of_common_shells
    (r : ℝ)
    (hs : CommonShellCount F₀ h₀ 5 r (fun _ _ => 1))
    (ht : HeightIncrementLimit F₀ h₀ 5)
    (hc : ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 5 r
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput R hG) :
    RankGoal F₀ := by
  let hS := localRootStability_conductor R hR
  have he := hs.calibrate hBW hA hC hS hP hred hI hG C hf (rootNegative R) (by decide) (by decide) ht
  have hcell := cellComparison_of_common_shells hC R H h₀ he hc
  rw [he] at hs
  exact actualRankGoal_of_sha_finiteness R H hBW hA hR hP hred hI hG C hf hGood hKT hMW
    (hs.saving hC (rootNegative R) h₀ (fun _ _ => by norm_num)) hcell hSha hpar

end SelmerRank
