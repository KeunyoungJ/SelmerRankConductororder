import SelmerRank.SelmerCharacterDual
import SelmerRank.CellOrbitRank

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def actualSelmerCorank (p : ℕ) [Fact p.Prime] (E : IsoClass K) : ℕ :=
  padicCorank p (InfiniteSelmer (shortCurve E.out) p)

abbrev actualTwoCorank : IsoClass K → ℕ := @actualSelmerCorank K _ _ 2 ⟨by decide⟩
abbrev actualFiveCorank : IsoClass K → ℕ := @actualSelmerCorank K _ _ 5 ⟨by decide⟩

theorem actualPrimaryCorankInput (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (p : ℕ) [Fact p.Prime] (hp : p ≤ 5) :
    PrimaryCorankInput p (actualSelmerCorank p : IsoClass K → ℕ) := by
  intro E
  obtain ⟨d,A,hA,hAf,⟨eSha⟩,⟨e⟩⟩ := infiniteSelmer_decomposition hC hred hI hG C hf E p hp
  refine ⟨d,A,hA,hAf,?_,⟨eSha⟩⟩
  unfold actualSelmerCorank
  rw [padicCorank_congr p e,padicCorank_padicProd_finite]

variable {hC : LocalConductorInput K}
variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hG hf hGood hKT in
theorem actualRankWithoutShaGoal_of_actual_corank
    (r₄ r₅ : ℝ)
    (ho₄ : UnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 5 r₅)
    (hKTall : KramerTunnellParityInput R)
    (hK : KramerCorankComparison (actualTwoCorank (K:=K)))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal F₀ := by
  have h₂ := @actualPrimaryCorankInput K _ _ hC hred hI hG C hf 2 ⟨by decide⟩ (by decide)
  have h₅ := @actualPrimaryCorankInput K _ _ hC hred hI hG C hf 5 ⟨by decide⟩ (by decide)
  exact actualRankWithoutShaGoal_of_cell_orbits R H hBW hA hR hP hred hI hG C hf hGood hKT
    r₄ r₅ ho₄ ho₅ ht₄ ht₅ hc₄ hc₅ actualTwoCorank actualFiveCorank h₂ (fun _ => h₅) hKTall hK hGM

end SelmerRank
