import SelmerRank.HigherKramerRamifiedGoals
import SelmerRank.HigherKramerAntiSigns

/-! The rank endpoints with the remaining tame ramified norm computation
restricted to cubics splitting over the base field. -/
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
    (hA' : TamePairSign R) (hB : TameSplitSign R) (hL : TameHalfSign R) (hM : TameAntiSign R) (hR : TameRationalSplitResidual R)

include h hA hS hI hP hf hBW hBrauer hW hG hN hA' hB hL hM hR in
theorem rank_direct_anti_signs (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_ramified_signs h R hA hS hI hP C hf hBW
    hBrauer hW hG hN hA' hB (kramer_half_signs R hL (kramer_anti_signs R hM hR)) hSha hpar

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
    (hA' : TamePairSign R) (hB : TameSplitSign R) (hL : TameHalfSign R) (hM : TameAntiSign R) (hR : TameRationalSplitResidual R)

include h hA hS hI hP hf hBW hBrauer hW hG hN hA' hB hL hM hR in
theorem relative_rank_direct_anti_signs
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_ramified_signs h R hA hS hI hP C hf hBW
    hBrauer hW hG hN hA' hB (kramer_half_signs R hL (kramer_anti_signs R hM hR)) hK hGM

end Relative

end SelmerRank.HigherRecord


