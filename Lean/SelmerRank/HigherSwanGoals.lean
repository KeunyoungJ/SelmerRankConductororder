import SelmerRank.HigherHilbertProductGoals
import SelmerRank.HigherSwanConductor

/-! The three manuscript conclusions with the wild conductor hypotheses isolated. -/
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
    (h : WildConductorInput K) (hW : WeilPGL2Input K) (hA : AbsolutePointHeightBound K)
    (hSt : LocalConductorStability (local_conductor_direct h)) (hP : PotentiallyMultiplicativeInput (local_conductor_direct h))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (negative : IsoClass K → Bool)

include h hW hA hSt hP hf hBW in
theorem mean_direct_wild
    (h₃ : OrrSL K 2)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData (local_conductor_direct h)).family negative) := by
  exact mean_direct_inertia (local_conductor_direct h) hW hA hSt hP C hf hBW negative
    h₃ h₂ h₄ h₅ hFive hBrauer

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K]
    (h : WildConductorInput K) (R : LocalRootNumberInput (local_conductor_direct h))
    (hW : WeilPGL2Input K) (hA : AbsolutePointHeightBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput (local_conductor_direct h))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₅ : OrrSL K 4)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include h hW hA hR hP hf hBW h₅ hFive hBrauer hKT in
theorem rank_direct_wild (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_hilbert_product R hW hA hR hP C hf hBW h₅
    hFive hBrauer hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    (h : WildConductorInput K) (R : LocalRootNumberInput (local_conductor_direct h))
    (hW : WeilPGL2Input K) (hA : GraphVojtaOffBoundary K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput (local_conductor_direct h))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include h hW hA hR hP hf hBW h₂ h₄ h₅ hFive hBrauer hKT in
theorem relative_rank_direct_wild
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_hilbert_product R hW hA hR hP C hf hBW
    h₂ h₄ h₅ hFive hBrauer hKT hK hGM

end Relative

end SelmerRank.HigherRecord

