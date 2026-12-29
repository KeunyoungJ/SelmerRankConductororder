import SelmerRank.UnitOrbitTransfer
import SelmerRank.AbsoluteRankShellTransfer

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

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hG hf hGood hKT in
theorem actualRankGoal_of_unit_orbits
    (r : ℝ)
    (ho : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r)
    (ht : HeightIncrementLimit F₀ h₀ 5)
    (hc : ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 5 r
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput R hG) :
    RankGoal F₀ := by
  have hMW := actualMordellWeil hC hred hI hG C hf
  have hS := localRootStability_conductor R hR
  have hs := ho.to_common hC (rootNegative R) hBW hA hS hP hred hI hG C hf (by decide) (by decide)
  exact actualRankGoal_of_common_shells R H hBW hA hR hP hred hI hG C hf hGood hKT hMW
    r hs ht hc hSha hpar

end SelmerRank
