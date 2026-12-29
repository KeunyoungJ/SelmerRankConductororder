import SelmerRank.HigherKramerPrimitiveGoals
import SelmerRank.HigherKramerUnramifiedDimension
import SelmerRank.HigherPotentialSign

/-! Rank estimates with a splitting-class sign input at negative j-order
and a norm-index comparison at tame unramified bad places. -/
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
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : WildPotentialInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hL : FiveLocalPoint K)
    (hBrauer : BrauerRestrictionInput K)
    (hU : TameUnramifiedDimension (local_conductor_direct (wild_conductor_of_positive h)))
    (hKT : KramerWildOrRamified R)

include h hA hS hI hP hf hBW hL hBrauer hU hKT in
theorem rank_direct_kramer_norm (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  have hR := local_sign_direct R hS hI
  have hB := kramer_primitive_direct R hR hU hKT
  exact rank_direct_kramer_primitive h R hA hR hP C hf hBW
    hL hBrauer hB hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : GraphVojtaOffBoundary K)
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : WildPotentialInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hL : FiveLocalPoint K)
    (hBrauer : BrauerRestrictionInput K)
    (hU : TameUnramifiedDimension (local_conductor_direct (wild_conductor_of_positive h)))
    (hKT : KramerWildOrRamified R)

include h hA hS hI hP hf hBW hL hBrauer hU hKT in
theorem relative_rank_direct_kramer_norm
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  have hR := local_sign_direct R hS hI
  have hB := kramer_primitive_direct R hR hU hKT
  exact relative_rank_direct_kramer_primitive h R hA hR hP C hf hBW
    hL hBrauer hB hK hGM

end Relative

end SelmerRank.HigherRecord

