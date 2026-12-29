import SelmerRank.HigherBadActualFive
import SelmerRank.HigherSignedActualFive

/-! Signed shell estimates at level five with the exceptional count
supplied by the residue sieve and the orbit average. -/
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

open QuarticComparison ContentShell

include hW hA hS hred hI hf hBW D hMattuck hInv hD N₀ hB hF hLine in
theorem unit_signed_five (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) :
    UniformShellSaving (Centered.rawDifference hC 5 5 (fun _ _ => 1)) := by
  apply actual_unit_signed_five hC T hW hA hS hred hI C hf hBW D hMattuck hInv hD N₀ hB hF hLine hSt hP
  intro k _ hk
  apply bad_estimate_five hC T hW hA hS hred hI C hf hBW.basic D hInv hD N₀ hB
    (actual_low_five hInv N₀ hF) hSt hP k _ _
  intro c q X Z _ t h p z hp ha hz hf'
  exact recover_unit_five hC c (T c) k X Z p hp ha hInv hD N₀ q t h z hz hSt hP hk
    (fun _ hv => hS c (Finset.mem_union_left _ hv)) hf'

include hW hA hS hred hI hf hBW D hMattuck hInv hD N₀ hB hF hLine in
theorem cell_signed_five (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c) :
    UniformShellSaving (Centered.rawDifference hC 5 5 (fun X E => ind (actualCellInside R H Γ i X E))) := by
  apply actual_cell_signed_five hC T hW hA hS hred hI C hf hBW D hMattuck hInv hD N₀ hB hF hLine R H Γ i hR hT
  intro k _ hk
  apply bad_estimate_five hC T hW hA hS hred hI C hf hBW.basic D hInv hD N₀ hB
    (actual_low_five hInv N₀ hF) hSt hP k _ _
  intro c q X Z hX t h p z hp ha hz hf'
  exact recover_cell_five hC c (T c) k X Z p hp ha hInv hD N₀ q t h z hz R H Γ i hR hk
    (hT c) hX hf'

end SelmerRank.HigherRecord
