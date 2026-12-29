import SelmerRank.HigherKramerSmallGoals
import SelmerRank.HigherKramerReferenceSign

/-! The isolated-root sign input is reduced to a single split reference at each tame place. -/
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
    (hA' : TamePairEquality R) (hL : TamePotentialReference R)

include h hA hS hI hP hf hBW hBrauer hW hU hX hG hN hA' hL in
theorem rank_direct_reference (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_odd_small h R hA hS hI hP C hf hBW
    hBrauer hW hU hX hG hN hA' (kramer_reference_sign R hS hI hL) hSha hpar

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
    (hA' : TamePairEquality R) (hL : TamePotentialReference R)

include h hA hS hI hP hf hBW hBrauer hW hU hX hG hN hA' hL in
theorem relative_rank_direct_reference
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_odd_small h R hA hS hI hP C hf hBW
    hBrauer hW hU hX hG hN hA' (kramer_reference_sign R hS hI hL) hK hGM

end Relative

end SelmerRank.HigherRecord


