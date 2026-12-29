import SelmerRank.TorsionFreeOrbitTransfer
import SelmerRank.AbsoluteCellOrbitRank

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)

include hBW hR hP hred hI hG hf hGood hKT in
theorem actualRankGoal_of_torsionFree_orbits
    (r : ℝ)
    (ho : TorsionFreeUnitOrbitEstimate hC (rootNegative R) h₀ 5 r)
    (ht : HeightIncrementLimit F₀ h₀ 5)
    (hc : ∀ Γ (i : CellIndex H Γ), TorsionFreeCellOrbitEstimate R H Γ i h₀ 5 r)
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput R hG) :
    RankGoal F₀ :=
  actualRankGoal_of_cell_orbits R H hBW (fixedExtension_of_supportBound hA)
    hR hP hred hI hG C hf hGood hKT r
    (ho.to_unit hC (rootNegative R) hred hI hG C hf h₀ (by decide) (by decide)) ht
    (fun Γ i => (hc Γ i).to_cell hred hI hG C hf R H Γ i h₀ (by decide) (by decide))
    hSha hpar

end SelmerRank
