import SelmerRank.HigherKramerWildGoals
import SelmerRank.HigherSwanDyadicGoals
import SelmerRank.HigherKramerOddSmall

/-! The remaining odd wild unramified norm input is restricted to exponents one and two. -/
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
    (h : DyadicAdditiveInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic h)))))
    (hA : AbsolutePointHeightBound K)
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : PotentialTwoInput (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic h)))))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hBrauer : BrauerRestrictionInput K)
    (hW : KramerWildRemaining R) (hU : WildOddSmallDimension (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic h))))) (hX : WildOddGoodSign R) (hG : TameRamifiedTwistSign R) (hN : TameConstantSign R)
    (hA' : TamePairEquality R) (hL : TameIsolatedSign R)

include h hA hS hI hP hf hBW hBrauer hW hU hX hG hN hA' hL in
theorem rank_direct_odd_small (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_dyadic h R hA hS hI hP C hf hBW
    hBrauer hW (kramer_odd_small _ hU) hX hG hN hA' hL hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    (h : DyadicAdditiveInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic h)))))
    (hA : GraphVojtaOffBoundary K)
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : PotentialTwoInput (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic h)))))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hBrauer : BrauerRestrictionInput K)
    (hW : KramerWildRemaining R) (hU : WildOddSmallDimension (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic h))))) (hX : WildOddGoodSign R) (hG : TameRamifiedTwistSign R) (hN : TameConstantSign R)
    (hA' : TamePairEquality R) (hL : TameIsolatedSign R)

include h hA hS hI hP hf hBW hBrauer hW hU hX hG hN hA' hL in
theorem relative_rank_direct_odd_small
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_dyadic h R hA hS hI hP C hf hBW
    hBrauer hW (kramer_odd_small _ hU) hX hG hN hA' hL hK hGM

end Relative

end SelmerRank.HigherRecord

