import SelmerRank.HigherKramerNormGoals
import SelmerRank.HigherKramerRootDimension

/-! Rank estimates requiring tame unramified norm parity only for
bad models whose short cubic has a root in the completion. -/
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
    (hU : TameRootDimension (local_conductor_direct (wild_conductor_of_positive h)))
    (hKT : KramerWildOrRamified R)

include h hA hS hI hP hf hBW hL hBrauer hU hKT in
theorem rank_direct_kramer_root (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  have hB := kramer_root_dimension _ hU
  exact rank_direct_kramer_norm h R hA hS hI hP C hf hBW
    hL hBrauer hB hKT hSha hpar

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
    (hU : TameRootDimension (local_conductor_direct (wild_conductor_of_positive h)))
    (hKT : KramerWildOrRamified R)

include h hA hS hI hP hf hBW hL hBrauer hU hKT in
theorem relative_rank_direct_kramer_root
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  have hB := kramer_root_dimension _ hU
  exact relative_rank_direct_kramer_norm h R hA hS hI hP C hf hBW
    hL hBrauer hB hKT hK hGM

end Relative

end SelmerRank.HigherRecord

