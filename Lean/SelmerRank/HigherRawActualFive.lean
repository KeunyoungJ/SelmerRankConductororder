import SelmerRank.HigherFiveLow
import SelmerRank.HigherOrbitTests
import SelmerRank.HigherPfaffianArrival
import SelmerRank.HigherPfaffianLocalBound
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalComparison HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticComparison
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance] CoverFive.finite
variable {K : Type} [Field K] [NumberField K] [Fintype (Class K)]
    (hC : LocalConductorInput K)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (hW : WeilPGL2Input K) (hA : OpenAITheoremAForFixedExtension K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (D : ∀ q : Class K, CoverFive q)
    (hMattuck : MattuckInput K)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (hF : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N₀)
    (hLine : StableLineInput K 5)

include hW hA hS hred hI hf hBW D hMattuck hInv hD N₀ hB hF hLine in
theorem actual_unit_upper_five (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) :
    OneSidedRank.RawUpper hC 5 (fun _ _ => 1) :=
  unit_upper_five_for hC T hInv hD N₀ hW hA hS hred hI C hf hBW D
    (fun c => pfaffian_local_shell _ _ hInv hD N₀ hB hMattuck (actual_low_five hInv N₀ hF)
      (fun _ hv => hS c (Finset.mem_union_left _ hv))
      (fun _ hv => hS c (Finset.mem_union_right _ hv)))
    TransportFive (transport_five_good hInv hD N₀) hSt hP (fun b _ => retained_models_five hInv hD N₀ hB hC _ T b hLine)

include hW hA hS hred hI hf hBW D hMattuck hInv hD N₀ hB hF hLine in
theorem actual_cell_upper_five (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c) :
    OneSidedRank.RawUpper hC 5 (fun X E => ind (actualCellInside R H Γ i X E)) :=
  cell_upper_five_for hC T hInv hD N₀ hW hA hS hred hI C hf hBW D
    (fun c => pfaffian_local_shell _ _ hInv hD N₀ hB hMattuck (actual_low_five hInv N₀ hF)
      (fun _ hv => hS c (Finset.mem_union_left _ hv))
      (fun _ hv => hS c (Finset.mem_union_right _ hv)))
    TransportFive (transport_five_good hInv hD N₀) R H Γ i hR hT (fun b _ => retained_models_five hInv hD N₀ hB hC _ T b hLine)

end SelmerRank.HigherRecord
