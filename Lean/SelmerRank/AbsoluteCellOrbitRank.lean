import SelmerRank.CellOrbitTransfer
import SelmerRank.AbsoluteOrbitRank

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
theorem actualRankGoal_of_cell_orbits
    (r : ℝ)
    (ho : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r)
    (ht : HeightIncrementLimit F₀ h₀ 5)
    (hc : ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 5 r)
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput R hG) :
    RankGoal F₀ := by
  exact actualRankGoal_of_unit_orbits R H hBW hA hR hP hred hI hG C hf hGood hKT
    r ho ht (fun Γ i => (hc Γ i).to_common R H Γ i hBW hA hR hred hI hG C hf h₀ (by decide) (by decide)) hSha hpar

end SelmerRank
