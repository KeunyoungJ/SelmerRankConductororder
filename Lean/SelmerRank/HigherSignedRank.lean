import SelmerRank.HigherIncrementFive
import SelmerRank.ActualMultiplicationAbsoluteRank

/-! Rank bounds with Sha finiteness. Only the level-five unit and individual twist
cell comparisons enter the rank argument. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized WeilPairAdmissible QuarticPoint HigherLocalComparison

variable {K : Type} [Field K] [NumberField K] [Fintype (PfaffianWeilBeta.Class K)]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₅ : OrrSingle K 4 5) (hM : MattuckInput K)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hOrbit : FisherFiveOpenOrbit)
    (hF : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N₀)
    (hLine : StableLineInput K 5)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

include H hW hA hR hP hred hI hf hBW h₅ hM hInv hD N₀ hOrbit hF hLine hGood hKT in
theorem rank_of_signed_shells (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  obtain ⟨O⟩ := h₅
  let D : ∀ q : PfaffianWeilBeta.Class K, CoverFive q := fun q => (orr_cover_five O q).some
  have hSt := localRootStability_conductor R hR
  apply actualRankGoal_of_sha_finiteness_actualMultiplication R H hBW.basic
    (fixedExtension_of_supportBound hA) hR hP hred hI C hf hGood hKT
    (actualMordellWeil_withoutGeometricInput hC hred hI C hf) _ _ hSha hpar
  · exact unit_increment_five hC hW hA hSt hP hred hI C hf hBW D hM
      hInv hD N₀ hOrbit hF hLine (rootNegative R)
  · exact cell_increment_five hC hW hA hSt hP hred hI C hf hBW D hM
      hInv hD N₀ hOrbit hF hLine R H hR

end SelmerRank.HigherRecord
