import SelmerRank.HigherKramerCenterGoals
import SelmerRank.HigherKramerSimpleResidual

/-! In the multiplicative case only the simple root norm calculation remains. -/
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
    (hU : TameSimpleResidual K)
    (hKT : KramerWildOrRamified R)

include h hA hS hI hP hf hBW hL hBrauer hU hKT in
theorem rank_direct_kramer_simple (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  have hB := kramer_simple_residual (local_conductor_direct (wild_conductor_of_positive h)) hU
  exact rank_direct_kramer_center h R hA hS hI hP C hf hBW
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
    (hU : TameSimpleResidual K)
    (hKT : KramerWildOrRamified R)

include h hA hS hI hP hf hBW hL hBrauer hU hKT in
theorem relative_rank_direct_kramer_simple
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  have hB := kramer_simple_residual (local_conductor_direct (wild_conductor_of_positive h)) hU
  exact relative_rank_direct_kramer_center h R hA hS hI hP C hf hBW
    hL hBrauer hB hKT hK hGM

end Relative

end SelmerRank.HigherRecord



