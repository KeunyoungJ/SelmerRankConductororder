import SelmerRank.HigherSignedRawFive
import SelmerRank.HigherShellPositive
import SelmerRank.HigherRawActualFive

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
theorem actual_unit_signed_five (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hbad : ∀ a, 0 < a → CubicPoint.cubicConductorPrecision hC hSt hP ≤ a → ∃ b ε t, WindowPowers 50 60 (Module.finrank ℚ K) a b ε t ∧
      BadEstimateFive hC (fun _ _ => 1) T hD N₀ D b ε a (fun c X => conductorTest (pfaffianActualInvariantPair hD N₀) 6 (chosenContent c) hC a X)) :
    UniformShellSaving (Centered.rawDifference hC 5 5 (fun _ _ => 1)) := by
  obtain ⟨a,ha,hc,hp,_⟩ := window_precision_five (K:=K) hInv hD N₀ (CubicPoint.cubicConductorPrecision hC hSt hP)
  obtain ⟨b,ε,t,hs,hbad'⟩ := hbad a ha hc
  have hExc : ∀ c, wildPlaces K ⊆ T c := fun c _ hv => hS c (Finset.mem_union_left _ hv)
  have hC₀ : ∀ c, contentSupport (chosenContent c) ⊆ T c := fun c _ hv => hS c (Finset.mem_union_right _ hv)
  have hL := actual_low_five hInv N₀ hF
  have hlocal := marked_shell_five hMattuck hExc hC₀ hInv hD N₀ hB hL
  exact signed_raw_five hC _ T TransportFive (transport_five_good hInv hD N₀) hInv hD N₀ hB hW (fun _ _ => Or.inr rfl)
    hA hS hred hI C hf _ (unit_estimate hC hBW.basic hA hSt hP) hBW a ha D _ b ε t hs hp
    (fun c X Z _ => selected_unit_five hC c (T c) b X Z a hInv hD N₀ hSt hP hc (hExc c))
    (joint_equality_unit (pfaffianActualInvariantPair hD N₀) 6 hC T (fun a v => localFive v hD N₀ a)
      (fun v => (invFive hD N₀) ∘ castIntegral v 50) PfaffianWeilSection.sectionJacobian 5 a
      (fun c => (hlocal c).1) ha (fun c => (hlocal c).2) (fun c => hp c (T c)) hSt hP hc hExc)
    (retained_models_ht_five hInv hD N₀ hB hC _ T b hLine) hL (fun X Z _ => raw_shell_nonneg hC hSt X Z) hbad'

include hW hA hS hred hI hf hBW D hMattuck hInv hD N₀ hB hF hLine in
theorem actual_cell_signed_five (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c)
    (hbad : ∀ a, 0 < a → CubicPoint.cubicCellPrecision R H Γ i hR ≤ a → ∃ b ε t, WindowPowers 50 60 (Module.finrank ℚ K) a b ε t ∧
      BadEstimateFive hC (fun X E => ind (actualCellInside R H Γ i X E)) T hD N₀ D b ε a (fun c X => cellTest (pfaffianActualInvariantPair hD N₀) 6 R H Γ i (chosenContent c) a X)) :
    UniformShellSaving (Centered.rawDifference hC 5 5 (fun X E => ind (actualCellInside R H Γ i X E))) := by
  obtain ⟨a,ha,hc,hp,_⟩ := window_precision_five (K:=K) hInv hD N₀ (CubicPoint.cubicCellPrecision R H Γ i hR)
  obtain ⟨b,ε,t,hs,hbad'⟩ := hbad a ha hc
  have hExc : ∀ c, wildPlaces K ⊆ T c := fun c _ hv => hS c (Finset.mem_union_left _ hv)
  have hC₀ : ∀ c, contentSupport (chosenContent c) ⊆ T c := fun c _ hv => hS c (Finset.mem_union_right _ hv)
  have hL := actual_low_five hInv N₀ hF
  have hlocal := marked_shell_five hMattuck hExc hC₀ hInv hD N₀ hB hL
  exact signed_raw_five hC _ T TransportFive (transport_five_good hInv hD N₀) hInv hD N₀ hB hW (fun X E => by unfold ind; split <;> simp)
    hA hS hred hI C hf _ (cell_estimate hC R H Γ i hR hBW.basic hA) hBW a ha D _ b ε t hs hp
    (fun c X Z hX => selected_cell_five hC c (T c) b X Z a hInv hD N₀ R H Γ i hR hc (hT c) hX)
    (joint_equality_cell (pfaffianActualInvariantPair hD N₀) 6 hC T (fun a v => localFive v hD N₀ a)
      (fun v => (invFive hD N₀) ∘ castIntegral v 50) PfaffianWeilSection.sectionJacobian 5 a
      (fun c => (hlocal c).1) ha (fun c => (hlocal c).2) (fun c => hp c (T c)) R H Γ i hR hc hT)
    (retained_models_ht_five hInv hD N₀ hB hC _ T b hLine) hL (cell_shell_nonneg hC R H Γ i hR) hbad'

end SelmerRank.HigherRecord
