import SelmerRank.HigherPfaffianOrbitGoals
import SelmerRank.HigherKramerOddGood
import SelmerRank.HigherKramerRamifiedBit

/-! Rank estimates with local parity proved for every tame good model apart from the ramified sign. -/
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
    (hs : TameRamifiedTwistSign R) (hKT : KramerBadInput R)

include h hA hR hP hf hBW hL hBrauer hs hKT in
theorem rank_direct_kramer_good (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_orbit h R hA hR hP C hf hBW
    hL hBrauer (kramer_good_direct R ((kramer_ramified_bit R).mpr hs) hKT) hSha hpar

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
    (hs : TameRamifiedTwistSign R) (hKT : KramerBadInput R)

include h hA hR hP hf hBW hL hBrauer hs hKT in
theorem relative_rank_direct_kramer_good
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_orbit h R hA hR hP C hf hBW
    hL hBrauer (kramer_good_direct R ((kramer_ramified_bit R).mpr hs) hKT) hK hGM

end Relative

end SelmerRank.HigherRecord


