import SelmerRank.HigherPotentialGoals
import SelmerRank.HigherFisherTrace

/-! The three endpoints with the degree-five invariant pair constructed from the trace polynomials. -/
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
theorem mean_direct_trace
    (hO : BhargavaHoPfaffianOrbit) (hL : FiveLocalPoint K)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData (local_conductor_direct (wild_conductor_of_positive h))).family negative) := by
  exact mean_direct_wild_potential h hA hP C hf hBW negative
    (fisher_formula_of_orbit_and_point hO hL) hBrauer

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : AbsolutePointHeightBound K)
    (hR : LocalBadSignStability R) (hP : WildPotentialInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hO : BhargavaHoPfaffianOrbit) (hL : FiveLocalPoint K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include h hA hR hP hf hBW hO hL hBrauer hKT in
theorem rank_direct_trace (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_wild_potential h R hA hR hP C hf hBW
    (fisher_formula_of_orbit_and_point hO hL) hBrauer hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    (h : PositiveSwanInput K) (R : LocalRootNumberInput (local_conductor_direct (wild_conductor_of_positive h)))
    (hA : GraphVojtaOffBoundary K)
    (hR : LocalBadSignStability R) (hP : WildPotentialInput (local_conductor_direct (wild_conductor_of_positive h)))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hO : BhargavaHoPfaffianOrbit) (hL : FiveLocalPoint K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include h hA hR hP hf hBW hO hL hBrauer hKT in
theorem relative_rank_direct_trace
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_wild_potential h R hA hR hP C hf hBW
    (fisher_formula_of_orbit_and_point hO hL) hBrauer hKT hK hGM

end Relative


end SelmerRank.HigherRecord
