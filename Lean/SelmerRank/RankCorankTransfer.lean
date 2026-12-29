import SelmerRank.ShaCorankFactors

set_option autoImplicit false
noncomputable section
open scoped Classical Topology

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
/-- The previously separate pointwise rank and Selmer size hypotheses
follow from geometric divisibility, Mordell-Weil and the primary decomposition.
The decomposition and the parity hypotheses must describe the actual coranks. -/
theorem actualRankWithoutShaGoal_of_primary (hs : IncrementComparison F₀ h₀ 5 (fun _ _ => 1))
    (hs₄ : IncrementComparison F₀ h₀ 4 (fun _ _ => 1))
    (hc₄ : CellComparison R H h₀ 4)
    (hc₅ : NumberField.IsTotallyReal K → CellComparison R H h₀ 5)
    (m₂ m₅ : IsoClass K → ℕ)
    (h₂ : @PrimaryCorankInput K _ _ 2 ⟨by decide⟩ m₂)
    (h₅ : NumberField.IsTotallyReal K → @PrimaryCorankInput K _ _ 5 ⟨by decide⟩ m₅)
    (hp₂ : ∀ Γ : FiniteTwistGroup K, RelativeParity F₀ (twistPartition Γ.val) m₂)
    (hp₅ : NumberField.IsTotallyReal K → ∀ E, rootNegative R E = decide (m₅ E % 2 = 1)) :
    RankWithoutShaGoal F₀ := by
  apply actualRankWithoutShaGoal_of_shells R H hBW hA hR hP hred hI hG C hf hGood hKT hMW
    hs hs₄ hc₄ hc₅ m₂ m₅
  · exact @primary_corank_rank K _ _ 2 ⟨by decide⟩ m₂ h₂
  · exact primary_corank_two_factors hMW hG (actualConductorData hC).candidateNorm (rootNegative R) m₂ h₂
  · exact hp₂
  · intro hreal
    exact @primary_corank_rank K _ _ 5 ⟨by decide⟩ m₅ (h₅ hreal)
  · intro hreal
    exact primary_corank_five_bound hMW hG (actualConductorData hC).candidateNorm (rootNegative R) m₅ (h₅ hreal)
  · exact hp₅

end SelmerRank
