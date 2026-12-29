import SelmerRank.CellOrbitTransfer
import SelmerRank.OrbitRank

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}

variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hG hf hGood hKT in
theorem actualRankWithoutShaGoal_of_cell_orbits
    (r₄ r₅ : ℝ)
    (ho₄ : UnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 5 r₅)
    (m₂ m₅ : IsoClass K → ℕ)
    (h₂ : @PrimaryCorankInput K _ _ 2 ⟨by decide⟩ m₂)
    (h₅ : NumberField.IsTotallyReal K → @PrimaryCorankInput K _ _ 5 ⟨by decide⟩ m₅)
    (hKTall : KramerTunnellParityInput R)
    (hK : KramerCorankComparison m₂)
    (hGM : TotallyRealCorankParityInput R m₅) :
    RankWithoutShaGoal F₀ := by
  exact actualRankWithoutShaGoal_of_unit_orbits R H hBW hA hR hP hred hI hG C hf hGood hKT
    r₄ r₅ ho₄ ho₅ ht₄ ht₅
    (fun Γ i => (hc₄ Γ i).to_common R H Γ i hBW hA hR hred hI hG C hf h₀ (by decide) (by decide))
    (fun htr Γ i => (hc₅ htr Γ i).to_common R H Γ i hBW hA hR hred hI hG C hf h₀ (by decide) (by decide))
    m₂ m₅ h₂ h₅ hKTall hK hGM

end SelmerRank
