import SelmerRank.HigherMattuckDirect
import SelmerRank.HigherCubicMeanDirect
import SelmerRank.HigherArchRankDirect

/-! The three manuscript endpoints with the local finite-index group derived internally. -/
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
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : AbsolutePointHeightBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (negative : IsoClass K → Bool)

include hW hA hSt hP hI hf hBW in
theorem mean_direct_local
    (h₃ : OrrSL K 2)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData hC).family negative) := by
  exact mean_direct_cubics hC hW hA hSt hP hI C hf hBW (mattuck_direct K) negative
    h₃ h₂ h₄ h₅ hFive hBrauer

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : AbsolutePointHeightBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₅ : OrrSL K 4)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hI hf hBW h₅ hFive hBrauer hKT in
theorem rank_direct_local (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_ramified R H hW hA hR hP hI C hf hBW h₅ (mattuck_direct K)
    hFive hBrauer hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : GraphVojtaOffBoundary K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hI hf hBW h₂ h₄ h₅ hFive hBrauer hKT in
theorem relative_rank_direct_local
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_arch R H hW hA hR hP hI C hf hBW
    h₂ h₄ h₅ (mattuck_direct K) hFive hBrauer hKT hK hGM

end Relative

end SelmerRank.HigherRecord
