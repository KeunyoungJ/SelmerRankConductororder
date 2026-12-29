import SelmerRank.HigherSignedRawFour
import SelmerRank.HigherShellPositive
import SelmerRank.HigherRawActualFour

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
theorem actual_unit_signed_four (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hbad : ∀ a, 0 < a → CubicPoint.cubicConductorPrecision hC hSt hP ≤ a → ∃ b ε t, WindowPowers 20 24 (Module.finrank ℚ K) a b ε t ∧
      BadEstimateFour hC (fun _ _ => 1) T D b ε a (fun c X => conductorTest quadricDeltaStarInvariantPair 24 (chosenContent c) hC a X)) :
    UniformShellSaving (Centered.rawDifference hC 4 4 (fun _ _ => 1)) := by
  obtain ⟨a,ha,hc,hp,_⟩ := window_precision_four (K:=K) (CubicPoint.cubicConductorPrecision hC hSt hP)
  obtain ⟨b,ε,t,hs,hbad'⟩ := hbad a ha hc
  have hExc : ∀ c, wildPlaces K ⊆ T c := fun c _ hv => hS c (Finset.mem_union_left _ hv)
  have hC₀ : ∀ c, contentSupport (chosenContent c) ⊆ T c := fun c _ hv => hS c (Finset.mem_union_right _ hv)
  have hL := actual_low_four hF
  have hlocal := marked_shell_four hMattuck hExc hC₀ hL
  exact signed_raw_four hC _ T hW (fun _ _ => Or.inr rfl)
    hA hS hred hI C hf _ (unit_estimate hC hBW.basic hA hSt hP) hBW a ha D _ b ε t hs hp
    (fun c X Z _ => selected_unit_four hC c (T c) b X Z a hSt hP hc (hExc c))
    (joint_equality_unit quadricDeltaStarInvariantPair 24 hC T (fun a v => localFour v a)
      (fun v => invFour ∘ castIntegral v 20) QuadricWeilCalibration.sectionJacobian 4 a
      (fun c => (hlocal c).1) ha (fun c => (hlocal c).2) (fun c => hp c (T c)) hSt hP hc hExc)
    (retained_models_ht_four hC _ T b hLine) hL (fun X Z _ => raw_shell_nonneg hC hSt X Z) hbad'

include hW hA hS hred hI hf hBW D hMattuck hF hLine in
theorem actual_cell_signed_four (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c)
    (hbad : ∀ a, 0 < a → CubicPoint.cubicCellPrecision R H Γ i hR ≤ a → ∃ b ε t, WindowPowers 20 24 (Module.finrank ℚ K) a b ε t ∧
      BadEstimateFour hC (fun X E => ind (actualCellInside R H Γ i X E)) T D b ε a (fun c X => cellTest quadricDeltaStarInvariantPair 24 R H Γ i (chosenContent c) a X)) :
    UniformShellSaving (Centered.rawDifference hC 4 4 (fun X E => ind (actualCellInside R H Γ i X E))) := by
  obtain ⟨a,ha,hc,hp,_⟩ := window_precision_four (K:=K) (CubicPoint.cubicCellPrecision R H Γ i hR)
  obtain ⟨b,ε,t,hs,hbad'⟩ := hbad a ha hc
  have hExc : ∀ c, wildPlaces K ⊆ T c := fun c _ hv => hS c (Finset.mem_union_left _ hv)
  have hC₀ : ∀ c, contentSupport (chosenContent c) ⊆ T c := fun c _ hv => hS c (Finset.mem_union_right _ hv)
  have hL := actual_low_four hF
  have hlocal := marked_shell_four hMattuck hExc hC₀ hL
  exact signed_raw_four hC _ T hW (fun X E => by unfold ind; split <;> simp)
    hA hS hred hI C hf _ (cell_estimate hC R H Γ i hR hBW.basic hA) hBW a ha D _ b ε t hs hp
    (fun c X Z hX => selected_cell_four hC c (T c) b X Z a R H Γ i hR hc (hT c) hX)
    (joint_equality_cell quadricDeltaStarInvariantPair 24 hC T (fun a v => localFour v a)
      (fun v => invFour ∘ castIntegral v 20) QuadricWeilCalibration.sectionJacobian 4 a
      (fun c => (hlocal c).1) ha (fun c => (hlocal c).2) (fun c => hp c (T c)) R H Γ i hR hc hT)
    (retained_models_ht_four hC _ T b hLine) hL (cell_shell_nonneg hC R H Γ i hR) hbad'

end SelmerRank.HigherRecord
