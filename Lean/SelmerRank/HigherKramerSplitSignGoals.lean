import SelmerRank.HigherKramerPairEqualityGoals
import SelmerRank.HigherKramerSplitSign

/-! The rational split sign comparison includes the
unscaled case. -/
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
    (hW : KramerWildPrimitive R) (hG : TameRamifiedTwistSign R) (hN : TameNoRootSign R)
    (hA' : TamePairEquality R) (hL : TameHalfSign R) (hM : TameAntiSign R) (hR : TameRationalSplitSign R)

include h hA hS hI hP hf hBW hBrauer hW hG hN hA' hL hM hR in
theorem rank_direct_split_sign (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_pair_equality h R hA hS hI hP C hf hBW
    hBrauer hW hG hN hA' (kramer_split_sign_of_rational R hR) hL hM hR hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : GraphVojtaOffBoundary K)
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : PotentialTwoInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hBrauer : BrauerRestrictionInput K)
    (hW : KramerWildPrimitive R) (hG : TameRamifiedTwistSign R) (hN : TameNoRootSign R)
    (hA' : TamePairEquality R) (hL : TameHalfSign R) (hM : TameAntiSign R) (hR : TameRationalSplitSign R)

include h hA hS hI hP hf hBW hBrauer hW hG hN hA' hL hM hR in
theorem relative_rank_direct_split_sign
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_pair_equality h R hA hS hI hP C hf hBW
    hBrauer hW hG hN hA' (kramer_split_sign_of_rational R hR) hL hM hR hK hGM

end Relative

end SelmerRank.HigherRecord





