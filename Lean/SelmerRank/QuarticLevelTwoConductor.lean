import SelmerRank.QuarticShellAggregation
import SelmerRank.QuarticLevelTwoMean
import SelmerRank.QuarticWeilInput

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank.QuarticComparison
open QuarticPoint

variable {K : Type} [Field K] [NumberField K]

/-- The uniform level-two orbit comparison with the Tamagawa coefficient. -/
theorem unitComparison_two (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (negative : IsoClass K → Bool)
    (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hHM : HasseMinkowskiTernaryInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hCohen : CohenQuarticSpecializationInput) (hIgusa : IgusaLocalChangeOfVariablesInput K)
    (hM : MattuckInput K) (hW : WeilPGL2Input K) : Centered.UnitComparison hC 2 2 := by
  rw [← quarticBodyCanonicalRatio_tamagawa hW]
  exact unitComparison_canonical hO hBW hA hC hS hP negative hCut C hf hHM hR hI hCohen hIgusa hM

/-- The level-two clause of the mean theorem for actual conductor and actual Selmer groups. -/
theorem conductorMean_two (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : ClosedPointSupportBound K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (negative : IsoClass K → Bool)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hHM : HasseMinkowskiTernaryInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hCohen : CohenQuarticSpecializationInput) (hIgusa : IgusaLocalChangeOfVariablesInput K)
    (hM : MattuckInput K) (hW : WeilPGL2Input K) :
    let F := (actualConductorData hC).family negative
    let h := actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative
    Populated F h ∧ (∀ E, Finite (F.selmer 2 E)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ErrorAt F h δ 2 3 := by
  let hV : OpenAITheoremAForFixedExtension K := fixedExtension_of_supportBound hA
  have h2 := unitComparison_two hO hBW hV hC hS hP negative
    (actualFiniteCutoffs hV hC negative) C hf hHM hR hI hCohen hIgusa hM hW
  exact levelTwoConductorMean hC negative hBW.basic hA hS hP hR hI C hf h2

end SelmerRank.QuarticComparison
