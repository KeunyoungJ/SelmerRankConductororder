import SelmerRank.HigherKramerOddGoodGoals
import SelmerRank.HigherKramerIsolatedAnti
import SelmerRank.HigherKramerIsolatedSplit

/-! The three separated-root comparisons follow from a single
normalized unit sign condition. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison

section Rank
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : AbsolutePointHeightBound K)
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : PotentialTwoInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hBrauer : BrauerRestrictionInput K)
    (hW : KramerWildResidual R) (hX : WildOddGoodSign R) (hG : TameRamifiedTwistSign R) (hN : TameNoRootSign R)
    (hA' : TamePairEquality R) (hL : TameIsolatedSign R)

include h hA hS hI hP hf hBW hBrauer hW hX hG hN hA' hL in
theorem rank_direct_isolated_sign (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_odd_good h R hA hS hI hP C hf hBW
    hBrauer hW hX hG hN hA' (kramer_isolated_half R hL) (kramer_isolated_anti R hL)
    (kramer_isolated_split R hL) hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : GraphVojtaOffBoundary K)
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : PotentialTwoInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hBrauer : BrauerRestrictionInput K)
    (hW : KramerWildResidual R) (hX : WildOddGoodSign R) (hG : TameRamifiedTwistSign R) (hN : TameNoRootSign R)
    (hA' : TamePairEquality R) (hL : TameIsolatedSign R)

include h hA hS hI hP hf hBW hBrauer hW hX hG hN hA' hL in
theorem relative_rank_direct_isolated_sign
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_odd_good h R hA hS hI hP C hf hBW
    hBrauer hW hX hG hN hA' (kramer_isolated_half R hL) (kramer_isolated_anti R hL)
    (kramer_isolated_split R hL) hK hGM

end Relative

end SelmerRank.HigherRecord







