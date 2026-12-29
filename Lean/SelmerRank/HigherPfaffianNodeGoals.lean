import SelmerRank.HigherPfaffianNodeSoluble
import SelmerRank.HigherKramerRootGoals

/-! The three endpoints with the order-one local point supplied by the marked residue calculation. -/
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
    (h : PositiveSwanInput K) (hA : AbsolutePointHeightBound K)
    (hP : WildPotentialInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (negative : IsoClass K → Bool)

include h hA hP hf hBW in
theorem mean_direct_node
    (hL : FiveUnitPoint K)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData (local_conductor_direct (wild_conductor_of_positive h))).family negative) := by
  exact mean_direct_orbit h hA hP C hf hBW negative
    (five_local_point_of_unit hL) hBrauer

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : AbsolutePointHeightBound K)
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : WildPotentialInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hL : FiveUnitPoint K)
    (hBrauer : BrauerRestrictionInput K)
    (hU : TameRootDimension (local_conductor_direct (wild_conductor_of_positive h)))
    (hKT : KramerWildOrRamified R)

include h hA hS hI hP hf hBW hL hBrauer hU hKT in
theorem rank_direct_node (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_kramer_root h R hA hS hI hP C hf hBW
    (five_local_point_of_unit hL) hBrauer hU hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : GraphVojtaOffBoundary K)
    (hS : PotentialSignInput R) (hI : IntegralJSignStability R) (hP : WildPotentialInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hL : FiveUnitPoint K)
    (hBrauer : BrauerRestrictionInput K)
    (hU : TameRootDimension (local_conductor_direct (wild_conductor_of_positive h)))
    (hKT : KramerWildOrRamified R)

include h hA hS hI hP hf hBW hL hBrauer hU hKT in
theorem relative_rank_direct_node
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_kramer_root h R hA hS hI hP C hf hBW
    (five_local_point_of_unit hL) hBrauer hU hKT hK hGM

end Relative

end SelmerRank.HigherRecord
