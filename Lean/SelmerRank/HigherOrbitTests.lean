import SelmerRank.HigherOrbitLayer
import SelmerRank.HigherRawUnitCellFive
set_option autoImplicit false
set_option maxHeartbeats 1600000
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
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (hW : WeilPGL2Input K) (hA : OpenAITheoremAForFixedExtension K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (D : ∀ q : Class K, CoverFive q)
    (hlocal : ∀ c, LocalShellData (pfaffianActualInvariantPair hD N₀) 6 (chosenContent c) (T c)
      (fun v => localFive v hD N₀ (chosenContent c)) (fun v => (invFive hD N₀) ∘ castIntegral v 50) PfaffianWeilSection.sectionJacobian 5)

include hInv hW hA hS hred hI hf hBW D hlocal in
theorem unit_upper_five_for (Pred : (Fin 50 → K) → Prop) (hPred : ∀ x, Pred x → Good cuspData5 x) (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hM : ∀ b, 0 < b → RetainedModelsFiveFor hC (fun _ _ => 1) T hD N₀ Pred b) :
    OneSidedRank.RawUpper hC 5 (fun _ _ => 1) := by
  obtain ⟨k,hk,hc,hp,b,ε,t,hs⟩ := window_precision_five (K:=K) hInv hD N₀ (CubicPoint.cubicConductorPrecision hC hSt hP)
  have hExc : ∀ c, wildPlaces K ⊆ T c := fun c _ hv => hS c (Finset.mem_union_left _ hv)
  exact layered_upper_five_for hC _ T hD N₀ Pred hPred hInv hW (fun _ _ => Or.inr rfl) hA hS hred hI C hf _
    (unit_estimate hC hBW.basic hA hSt hP) hBW k hk D _ b ε t hs hp
    (fun c X Z _ => selected_unit_five hC c (T c) b X Z k hInv hD N₀ hSt hP hc (hExc c))
    (joint_unit (pfaffianActualInvariantPair hD N₀) 6 hC T (fun a v => localFive v hD N₀ a)
      (fun v => (invFive hD N₀) ∘ castIntegral v 50) PfaffianWeilSection.sectionJacobian 5 k hlocal hSt hP hc hExc)
    (hM b hs.positive)

include hInv hW hA hS hred hI hf hBW D hlocal in
theorem cell_upper_five_for (Pred : (Fin 50 → K) → Prop) (hPred : ∀ x, Pred x → Good cuspData5 x) (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c)
    (hM : ∀ b, 0 < b → RetainedModelsFiveFor hC (fun X E => ind (actualCellInside R H Γ i X E)) T hD N₀ Pred b) :
    OneSidedRank.RawUpper hC 5 (fun X E => ind (actualCellInside R H Γ i X E)) := by
  obtain ⟨k,hk,hc,hp,b,ε,t,hs⟩ := window_precision_five (K:=K) hInv hD N₀ (CubicPoint.cubicCellPrecision R H Γ i hR)
  exact layered_upper_five_for hC _ T hD N₀ Pred hPred hInv hW (fun X E => by unfold ind; split <;> simp)
    hA hS hred hI C hf _ (cell_estimate hC R H Γ i hR hBW.basic hA) hBW k hk D _
    b ε t hs hp (fun c X Z hX => selected_cell_five hC c (T c) b X Z k hInv hD N₀ R H Γ i hR hc (hT c) hX)
    (joint_cell (pfaffianActualInvariantPair hD N₀) 6 hC T (fun a v => localFive v hD N₀ a)
      (fun v => (invFive hD N₀) ∘ castIntegral v 50) PfaffianWeilSection.sectionJacobian 5 k hlocal R H Γ i hR hc hT)
    (hM b hs.positive)

end SelmerRank.HigherRecord
