import SelmerRank.HigherLowerIncrements
import SelmerRank.HigherIncrementFour
import SelmerRank.HigherIncrementFive

/-! Selmer averages. Use the four unit shell comparisons on one
conductor sample. At level four the centered increment subtracts
the level-two size before restoring its mean. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized WeilPairAdmissible QuarticPoint HigherLocalComparison

variable {K : Type} [Field K] [NumberField K] [Fintype (QuadricWeilBeta.Class K)] [Fintype (PfaffianWeilBeta.Class K)]
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hM : MattuckInput K) (negative : IsoClass K → Bool)

include hW hA hSt hP hred hI hf hBW hM in
theorem mean_of_signed_shells
    (hO₂ : QuarticOrrSiegelCoverInput K) (hHM : HasseMinkowskiTernaryInput K)
    (hCohen : CohenQuarticSpecializationInput) (hIgusa : IgusaLocalChangeOfVariablesInput K)
    (hO₃ : CubicOrrSiegelCoverInput K)
    (hInv₃ : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hF₃ : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (h₂ : OrrSingle K 1 4) (h₄ : OrrSingle K 3 4) (h₅ : OrrSingle K 4 5)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hLine₄ : StableLineInput K 4)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hOrbit : FisherFiveOpenOrbit)
    (hF₅ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N₀)
    (hLine₅ : StableLineInput K 5) :
    MeanGoal ((actualConductorData hC).family negative) := by
  obtain ⟨⟨D₄⟩,⟨D₅⟩⟩ := orr_covers h₂ h₄ h₅
  apply actualMeanGoal_of_shells_actualMultiplication hBW.basic (fixedExtension_of_supportBound hA)
    hC hSt hP hred hI C hf negative
  intro m hm hm'
  interval_cases m
  · exact unit_increment_two hC hW hA hSt hP hred hI C hf hBW hM negative hO₂ hHM hCohen hIgusa
  · exact unit_increment_three hC hW hA hSt hP hred hI C hf hBW hM negative hO₃ hInv₃ hF₃
  · exact unit_increment_four hC hW hA hSt hP hred hI C hf hBW D₄ hM hF₄ hLine₄ negative
  · exact unit_increment_five hC hW hA hSt hP hred hI C hf hBW D₅ hM
      hInv hD N₀ hOrbit hF₅ hLine₅ negative

end SelmerRank.HigherRecord
