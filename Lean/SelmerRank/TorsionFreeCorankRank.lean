import SelmerRank.TorsionFreeOrbitTransfer
import SelmerRank.ActualCorankFinite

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
theorem actualRankWithoutShaGoal_of_torsionFree_orbits
    (r₄ r₅ : ℝ)
    (ho₄ : TorsionFreeUnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : TorsionFreeUnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), TorsionFreeCellOrbitEstimate R H Γ i h₀ 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), TorsionFreeCellOrbitEstimate R H Γ i h₀ 5 r₅)
    (hKTall : KramerTunnellNonsquare R)
    (hK : KramerCorankNonsquare (actualTwoCorank (K:=K)))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal F₀ :=
  actualRankWithoutShaGoal_of_nonsquare_parity R H hBW (fixedExtension_of_supportBound hA)
    hR hP hred hI hG C hf hGood hKT r₄ r₅
    (ho₄.to_unit hC (rootNegative R) hred hI hG C hf h₀ (by decide) (by decide))
    (ho₅.to_unit hC (rootNegative R) hred hI hG C hf h₀ (by decide) (by decide))
    ht₄ ht₅
    (fun Γ i => (hc₄ Γ i).to_cell hred hI hG C hf R H Γ i h₀ (by decide) (by decide))
    (fun hreal Γ i => (hc₅ hreal Γ i).to_cell hred hI hG C hf R H Γ i h₀ (by decide) (by decide))
    hKTall hK hGM

end SelmerRank
