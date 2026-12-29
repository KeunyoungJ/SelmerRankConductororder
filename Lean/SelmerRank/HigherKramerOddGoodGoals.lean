import SelmerRank.HigherKramerSplitSignGoals
import SelmerRank.HigherKramerWildResidual

/-! The rank endpoints after separating good reduction at
odd wild places from the wild norm obligation. -/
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
    (hA' : TamePairEquality R) (hL : TameHalfSign R) (hM : TameAntiSign R) (hR : TameRationalSplitSign R)

include h hA hS hI hP hf hBW hBrauer hW hX hG hN hA' hL hM hR in
theorem rank_direct_odd_good (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_split_sign h R hA hS hI hP C hf hBW
    hBrauer (kramer_wild_residual R hW hX) hG hN hA' hL hM hR hSha hpar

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
    (hA' : TamePairEquality R) (hL : TameHalfSign R) (hM : TameAntiSign R) (hR : TameRationalSplitSign R)

include h hA hS hI hP hf hBW hBrauer hW hX hG hN hA' hL hM hR in
theorem relative_rank_direct_odd_good
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_split_sign h R hA hS hI hP C hf hBW
    hBrauer (kramer_wild_residual R hW hX) hG hN hA' hL hM hR hK hGM

end Relative

end SelmerRank.HigherRecord






