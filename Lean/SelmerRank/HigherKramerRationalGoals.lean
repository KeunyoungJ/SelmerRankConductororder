import SelmerRank.HigherKramerAntiGoals
import SelmerRank.HigherKramerRationalSign

/-! The remaining tame ramified inputs are sign comparisons
with point norm dimensions computed in the formalization. -/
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
    (hA' : TamePairSign R) (hB : TameSplitSign R) (hL : TameHalfSign R) (hM : TameAntiSign R) (hR : TameRationalSplitSign R)

include h hA hS hI hP hf hBW hBrauer hW hG hN hA' hB hL hM hR in
theorem rank_direct_tame_signs (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_anti_signs h R hA hS hI hP C hf hBW
    hBrauer hW hG hN hA' hB hL hM (kramer_rational_split_sign R hR) hSha hpar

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
    (hA' : TamePairSign R) (hB : TameSplitSign R) (hL : TameHalfSign R) (hM : TameAntiSign R) (hR : TameRationalSplitSign R)

include h hA hS hI hP hf hBW hBrauer hW hG hN hA' hB hL hM hR in
theorem relative_rank_direct_tame_signs
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_anti_signs h R hA hS hI hP C hf hBW
    hBrauer hW hG hN hA' hB hL hM (kramer_rational_split_sign R hR) hK hGM

end Relative

end SelmerRank.HigherRecord



