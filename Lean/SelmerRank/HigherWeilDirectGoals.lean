import SelmerRank.HigherOrrDirectGoals
import SelmerRank.HigherWeilRankTwo

/-! The three manuscript endpoints with the split PGL₂ volume evaluated by the rank-one unfolding. -/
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
    (hC : LocalConductorInput K) (hA : AbsolutePointHeightBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (negative : IsoClass K → Bool)

include hA hSt hP hf hBW in
theorem mean_direct_weil
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData hC).family negative) := by
  exact mean_direct_sl hC (weil_pgl2_direct K) hA hSt hP C hf hBW negative
    hFive hBrauer

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (hA : AbsolutePointHeightBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include hA hR hP hf hBW hFive hBrauer hKT in
theorem rank_direct_weil (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_sl R (weil_pgl2_direct K) hA hR hP C hf hBW
    hFive hBrauer hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (hA : GraphVojtaOffBoundary K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include hA hR hP hf hBW hFive hBrauer hKT in
theorem relative_rank_direct_weil
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_sl R (weil_pgl2_direct K) hA hR hP C hf hBW
    hFive hBrauer hKT hK hGM

end Relative


end SelmerRank.HigherRecord
