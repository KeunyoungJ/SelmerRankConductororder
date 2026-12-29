import SelmerRank.HigherRelativeRank
import SelmerRank.HigherOrrCover
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison

variable {K : Type} [Field K] [NumberField K] [Fintype (QuadricWeilBeta.Class K)] [Fintype (PfaffianWeilBeta.Class K)]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSingle K 1 4) (h₄ : OrrSingle K 3 4) (h₅ : OrrSingle K 4 5)
    (hMattuck : MattuckInput K)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hLine₄ : StableLineInput K 4)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hOrbit : FisherFiveOpenOrbit)
    (hF₅ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N₀)
    (hLine₅ : StableLineInput K 5)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

include H hW hA hR hP hred hI hf hBW h₂ h₄ h₅ hMattuck hF₄ hLine₄ hInv hD N₀ hOrbit hF₅ hLine₅ hGood hKT in
theorem relative_rank_of_orr (hKTall : KramerTunnellNonsquare R)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  obtain ⟨⟨D₄⟩,⟨D₅⟩⟩ := orr_covers h₂ h₄ h₅
  exact relative_rank_of_actual_upper R H hW hA hR hP hred hI C hf hBW D₄ D₅ hMattuck
    hF₄ hLine₄ hInv hD N₀ hOrbit hF₅ hLine₅ hGood hKT hKTall hK hGM

end SelmerRank.HigherRecord
