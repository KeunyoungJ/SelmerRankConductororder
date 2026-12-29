import SelmerRank.HigherRawUnitCellFour
import SelmerRank.HigherQuadricArrival
import SelmerRank.HigherQuadricLocalBound
import SelmerRank.HigherLowLift

/-! Level four with the local mass and retained-model conditions
supplied by the preceding constructions. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalComparison HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticComparison
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance] CoverFour.finite
variable {K : Type} [Field K] [NumberField K] [Fintype (Class K)]
    (hC : LocalConductorInput K)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (hW : WeilPGL2Input K) (hA : OpenAITheoremAForFixedExtension K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (D : ∀ q : Class K, CoverFour q)
    (hMattuck : MattuckInput K)
    (hF : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hLine : StableLineInput K 4)

include hW hA hS hred hI hf hBW D hMattuck hF hLine in
theorem actual_unit_upper_four (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) :
    OneSidedRank.RawUpper hC 4 (fun _ _ => 1) :=
  unit_upper_four hC T hW hA hS hred hI C hf hBW D
    (fun c => quadric_local_shell _ _ hMattuck (actual_low_four hF)
      (fun _ hv => hS c (Finset.mem_union_left _ hv))
      (fun _ hv => hS c (Finset.mem_union_right _ hv)))
    hSt hP (fun b _ => retained_models_four hC _ T b hLine)

include hW hA hS hred hI hf hBW D hMattuck hF hLine in
theorem actual_cell_upper_four (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c) :
    OneSidedRank.RawUpper hC 4 (fun X E => ind (actualCellInside R H Γ i X E)) :=
  cell_upper_four hC T hW hA hS hred hI C hf hBW D
    (fun c => quadric_local_shell _ _ hMattuck (actual_low_four hF)
      (fun _ hv => hS c (Finset.mem_union_left _ hv))
      (fun _ hv => hS c (Finset.mem_union_right _ hv)))
    R H Γ i hR hT (fun b _ => retained_models_four hC _ T b hLine)

end SelmerRank.HigherRecord
