import SelmerRank.HigherWeilDirectGoals
import SelmerRank.HigherSwanPositive
import SelmerRank.HigherSwanNeighborhood

/-! The three manuscript conclusions with the wild conductor estimates restricted to positive contributions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison

section Mean
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (hA : AbsolutePointHeightBound K)
    (hP : PotentiallyMultiplicativeInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (negative : IsoClass K → Bool)

include h hA hP hf hBW in
theorem mean_direct_positive_swan
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData (local_conductor_direct (wild_conductor_of_positive h))).family negative) := by
  exact mean_direct_weil (local_conductor_direct (wild_conductor_of_positive h)) hA
    (local_conductor_stability_direct _) hP C hf hBW negative
    hFive hBrauer

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : AbsolutePointHeightBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include h hA hR hP hf hBW hFive hBrauer hKT in
theorem rank_direct_positive_swan (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_weil R hA hR hP C hf hBW
    hFive hBrauer hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : GraphVojtaOffBoundary K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include h hA hR hP hf hBW hFive hBrauer hKT in
theorem relative_rank_direct_positive_swan
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_weil R hA hR hP C hf hBW
    hFive hBrauer hKT hK hGM

end Relative

end SelmerRank.HigherRecord


