import SelmerRank.HigherKramerGoodGoals
import SelmerRank.HigherKramerReverse

/-! Rank estimates using local norm parity only for primitive short equations outside tame good reduction. -/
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
    (hR : LocalBadSignStability R) (hP : WildPotentialInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hL : FiveLocalPoint K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerPrimitiveInput R)

include h hA hR hP hf hBW hL hBrauer hKT in
theorem rank_direct_kramer_primitive (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  have hB := kramer_bad_direct R hKT
  have hs := (kramer_uniformizer_sign R hR).mpr (kramer_uniformizer_of_bad R hB)
  exact rank_direct_kramer_good h R hA hR hP C hf hBW
    hL hBrauer hs hB hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : GraphVojtaOffBoundary K)
    (hR : LocalBadSignStability R) (hP : WildPotentialInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hL : FiveLocalPoint K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerPrimitiveInput R)

include h hA hR hP hf hBW hL hBrauer hKT in
theorem relative_rank_direct_kramer_primitive
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  have hB := kramer_bad_direct R hKT
  have hs := (kramer_uniformizer_sign R hR).mpr (kramer_uniformizer_of_bad R hB)
  exact relative_rank_direct_kramer_good h R hA hR hP C hf hBW
    hL hBrauer hs hB hK hGM

end Relative

end SelmerRank.HigherRecord

