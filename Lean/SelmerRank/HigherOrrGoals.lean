import SelmerRank.HigherOrrSL
import SelmerRank.HigherSignedMean
import SelmerRank.HigherSignedRank
import SelmerRank.HigherOrrRelative

/-! Use the same restriction-of-scalars reduction theorem for the
higher degrees in the mean and rank arguments. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison

section Mean
variable {K : Type} [Field K] [NumberField K] [Fintype (QuadricWeilBeta.Class K)] [Fintype (PfaffianWeilBeta.Class K)]
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hM : MattuckInput K) (negative : IsoClass K → Bool)

include hW hA hSt hP hred hI hf hBW hM in
theorem mean_of_orr_sl
    (hO₂ : QuarticOrrSiegelCoverInput K) (hHM : HasseMinkowskiTernaryInput K)
    (hCohen : CohenQuarticSpecializationInput) (hIgusa : IgusaLocalChangeOfVariablesInput K)
    (hO₃ : CubicOrrSiegelCoverInput K)
    (hInv₃ : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hF₃ : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hLine₄ : StableLineInput K 4)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hOrbit : FisherFiveOpenOrbit)
    (hF₅ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N₀)
    (hLine₅ : StableLineInput K 5) :
    MeanGoal ((actualConductorData hC).family negative) :=
  mean_of_signed_shells hC hW hA hSt hP hred hI C hf hBW hM negative
    hO₂ hHM hCohen hIgusa hO₃ hInv₃ hF₃
    (orr_single_of_sl h₂ (by decide) (by decide))
    (orr_single_of_sl h₄ (by decide) (by decide))
    (orr_single_of_sl h₅ (by decide) (by decide))
    hF₄ hLine₄ hInv hD N₀ hOrbit hF₅ hLine₅

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K] [Fintype (PfaffianWeilBeta.Class K)]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₅ : OrrSL K 4) (hM : MattuckInput K)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hOrbit : FisherFiveOpenOrbit)
    (hF : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N₀)
    (hLine : StableLineInput K 5)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

include H hW hA hR hP hred hI hf hBW h₅ hM hInv hD N₀ hOrbit hF hLine hGood hKT in
theorem rank_of_orr_sl (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) :=
  rank_of_signed_shells R H hW hA hR hP hred hI C hf hBW
    (orr_single_of_sl h₅ (by decide) (by decide))
    hM hInv hD N₀ hOrbit hF hLine hGood hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K] [Fintype (QuadricWeilBeta.Class K)] [Fintype (PfaffianWeilBeta.Class K)]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hMattuck : MattuckInput K)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hLine₄ : StableLineInput K 4)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hOrbit : FisherFiveOpenOrbit)
    (hF₅ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N₀)
    (hLine₅ : StableLineInput K 5)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

include H hW hA hR hP hred hI hf hBW h₂ h₄ h₅ hMattuck hF₄ hLine₄ hInv hD N₀ hOrbit hF₅ hLine₅ hGood hKT in
theorem relative_rank_of_orr_sl (hKTall : KramerTunnellNonsquare R)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) :=
  relative_rank_of_orr R H hW hA hR hP hred hI C hf hBW
    (orr_single_of_sl h₂ (by decide) (by decide))
    (orr_single_of_sl h₄ (by decide) (by decide))
    (orr_single_of_sl h₅ (by decide) (by decide))
    hMattuck hF₄ hLine₄ hInv hD N₀ hOrbit hF₅ hLine₅ hGood hKT hKTall hK hGM

end Relative

end SelmerRank.HigherRecord
