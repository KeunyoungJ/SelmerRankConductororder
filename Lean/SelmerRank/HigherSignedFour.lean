import SelmerRank.HigherBadActualFour
import SelmerRank.HigherSignedActualFour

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

open QuarticComparison ContentShell

include hW hA hS hred hI hf hBW D hMattuck hF hLine in
theorem unit_signed_four (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) :
    UniformShellSaving (Centered.rawDifference hC 4 4 (fun _ _ => 1)) := by
  refine actual_unit_signed_four hC T hW hA hS hred hI C hf hBW D hMattuck hF hLine hSt hP ?_
  intro k _ hk
  refine bad_estimate_four hC T hW hA hS hred hI C hf hBW.basic D (actual_low_four hF) hSt hP k _ _ ?_
  intro c q X Z _ t ht p z hp ha hz
  exact recover_unit_four hC c (T c) k X Z p hp ha q t ht z hz hSt hP hk
    (fun _ hv => hS c (Finset.mem_union_left _ hv))

include hW hA hS hred hI hf hBW D hMattuck hF hLine in
theorem cell_signed_four (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c) :
    UniformShellSaving (Centered.rawDifference hC 4 4 (fun X E => ind (actualCellInside R H Γ i X E))) := by
  refine actual_cell_signed_four hC T hW hA hS hred hI C hf hBW D hMattuck hF hLine R H Γ i hR hT ?_
  intro k _ hk
  refine bad_estimate_four hC T hW hA hS hred hI C hf hBW.basic D (actual_low_four hF) hSt hP k _ _ ?_
  intro c q X Z hX t ht p z hp ha hz
  exact recover_cell_four hC c (T c) k X Z p hp ha q t ht z hz R H Γ i hR hk (hT c) hX

end SelmerRank.HigherRecord
