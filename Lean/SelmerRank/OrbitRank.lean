import SelmerRank.UnitOrbitTransfer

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
theorem actualRankWithoutShaGoal_of_unit_orbits
    (r₄ r₅ : ℝ)
    (ho₄ : UnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 4 r₄
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 5 r₅
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (m₂ m₅ : IsoClass K → ℕ)
    (h₂ : @PrimaryCorankInput K _ _ 2 ⟨by decide⟩ m₂)
    (h₅ : NumberField.IsTotallyReal K → @PrimaryCorankInput K _ _ 5 ⟨by decide⟩ m₅)
    (hKTall : KramerTunnellParityInput R)
    (hK : KramerCorankComparison m₂)
    (hGM : TotallyRealCorankParityInput R m₅) :
    RankWithoutShaGoal F₀ := by
  have hMW := actualMordellWeil hC hred hI hG C hf
  have hS := localRootStability_conductor R hR
  have hs₄ := ho₄.to_common hC (rootNegative R) hBW hA hS hP hred hI hG C hf (by decide) (by decide)
  have hs₅ := ho₅.to_common hC (rootNegative R) hBW hA hS hP hred hI hG C hf (by decide) (by decide)
  exact actualRankWithoutShaGoal_of_common_shells R H hBW hA hR hP hred hI hG C hf hGood hKT hMW
    r₄ r₅ hs₄ hs₅ ht₄ ht₅ hc₄ hc₅ m₂ m₅ h₂ h₅ hKTall hK hGM

end SelmerRank
