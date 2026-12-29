import SelmerRank.HigherKramerReferenceGoals
import SelmerRank.HigherSwanDyadicOgg

/-! The three endpoints with only the dyadic positive conductor bound as wild conductor inputs. -/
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
    (h : DyadicConductorBoundInput K) (hA : AbsolutePointHeightBound K)
    (hP : PotentialTwoInput (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic (swan_dyadic_additive_of_bound h))))))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (negative : IsoClass K → Bool)

include h hA hP hf hBW in
theorem mean_direct_dyadic_conductor
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic (swan_dyadic_additive_of_bound h)))))).family negative) := by
  exact mean_direct_three (swan_positive_of_additive (swan_additive_of_dyadic (swan_dyadic_additive_of_bound h))) hA hP C hf hBW negative hBrauer

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K]
    (h : DyadicConductorBoundInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic (swan_dyadic_additive_of_bound h))))))
    (hA : AbsolutePointHeightBound K)
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : PotentialTwoInput (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic (swan_dyadic_additive_of_bound h))))))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hBrauer : BrauerRestrictionInput K)
    (hW : KramerWildRemaining R) (hU : WildOddSmallDimension (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic (swan_dyadic_additive_of_bound h)))))) (hX : WildOddGoodSign R) (hG : TameRamifiedTwistSign R) (hN : TameConstantSign R)
    (hA' : TamePairEquality R) (hL : TamePotentialReference R)

include h hA hS hI hP hf hBW hBrauer hW hU hX hG hN hA' hL in
theorem rank_direct_dyadic_conductor (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_reference (swan_dyadic_additive_of_bound h) R hA hS hI hP C hf hBW
    hBrauer hW hU hX hG hN hA' hL hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    (h : DyadicConductorBoundInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic (swan_dyadic_additive_of_bound h))))))
    (hA : GraphVojtaOffBoundary K)
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : PotentialTwoInput (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic (swan_dyadic_additive_of_bound h))))))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hBrauer : BrauerRestrictionInput K)
    (hW : KramerWildRemaining R) (hU : WildOddSmallDimension (local_conductor_direct (wild_conductor_of_positive (swan_positive_of_additive (swan_additive_of_dyadic (swan_dyadic_additive_of_bound h)))))) (hX : WildOddGoodSign R) (hG : TameRamifiedTwistSign R) (hN : TameConstantSign R)
    (hA' : TamePairEquality R) (hL : TamePotentialReference R)

include h hA hS hI hP hf hBW hBrauer hW hU hX hG hN hA' hL in
theorem relative_rank_direct_dyadic_conductor
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_reference (swan_dyadic_additive_of_bound h) R hA hS hI hP C hf hBW
    hBrauer hW hU hX hG hN hA' hL hK hGM

end Relative

end SelmerRank.HigherRecord
