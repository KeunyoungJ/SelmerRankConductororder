import SelmerRank.HigherReductionEndpoints
import SelmerRank.HigherFieldContact

/-! The relative rank endpoint with the full boundary excluded in the
fixed-field Vojta inequality and the reduction law proved internally. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison

section Relative
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : GraphVojtaOffBoundary K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hMattuck : MattuckInput K)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hI hf hBW h₂ h₄ h₅ hMattuck hFive hBrauer hGood hKT in
theorem relative_rank_off_boundary (hArch : KramerTunnellArchInput K)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_reduction R H hW (graph_vojta_off_boundary.mp hA) hR hP hI C hf hBW
    h₂ h₄ h₅ hMattuck hFive hBrauer hGood hKT hArch hK hGM

end Relative

end SelmerRank.HigherRecord
