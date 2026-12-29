import SelmerRank.HigherHilbertQuadratic
import SelmerRank.HigherHilbertGoals
import SelmerRank.HigherInertiaGoals
import SelmerRank.HigherMattuckGoals
import SelmerRank.HigherCubicMeanDirect
import SelmerRank.HigherArchRankDirect

/-! The two rank endpoints with the norm indices at every place derived internally. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison


def HilbertReciprocityInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ d a : Kˣ, (∑ᶠ v : FinitePrime K, finiteHilbertBit v d a) +
    ∑ w : NumberField.InfinitePlace K, archHilbertBit w d a = 0

theorem hilbert_of_reciprocity {K : Type} [Field K] [NumberField K]
    (H : HilbertReciprocityInput K) : HilbertInput K :=
  hilbert_of_wild ⟨fun v _ _ h => (hilbert_nonsplit_index v _ h).dvd, H⟩

section Rank
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertReciprocityInput K)
    (hW : WeilPGL2Input K) (hA : AbsolutePointHeightBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₅ : OrrSL K 4)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hf hBW h₅ hFive hBrauer hKT in
theorem rank_direct_reciprocity (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact rank_direct_inertia R (hilbert_of_reciprocity H) hW hA hR hP C hf hBW h₅
    hFive hBrauer hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertReciprocityInput K)
    (hW : WeilPGL2Input K) (hA : GraphVojtaOffBoundary K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hf hBW h₂ h₄ h₅ hFive hBrauer hKT in
theorem relative_rank_direct_reciprocity
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_direct_inertia R (hilbert_of_reciprocity H) hW hA hR hP C hf hBW
    h₂ h₄ h₅ hFive hBrauer hKT hK hGM

end Relative

end SelmerRank.HigherRecord



