import SelmerRank.HigherLayeredUpperFour

/-! The two actual tests at level 4, with precision and exponent
chosen before the shell parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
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
    (hlocal : ∀ c, LocalShellData quadricDeltaStarInvariantPair 24 (chosenContent c) (T c)
      (fun v => localFour v (chosenContent c)) (fun v => invFour ∘ castIntegral v 20) QuadricWeilCalibration.sectionJacobian 4)

include hW hA hS hred hI hf hBW D hlocal in
theorem unit_upper_four (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hM : ∀ b, 0 < b → RetainedModelsFour hC (fun _ _ => 1) T b) :
    OneSidedRank.RawUpper hC 4 (fun _ _ => 1) := by
  obtain ⟨k,hk,hc,hp,b,ε,t,hs⟩ := window_precision_four (K:=K) (CubicPoint.cubicConductorPrecision hC hSt hP)
  have hExc : ∀ c, wildPlaces K ⊆ T c := fun c _ hv => hS c (Finset.mem_union_left _ hv)
  exact layered_upper_four hC _ T hW (fun _ _ => Or.inr rfl) hA hS hred hI C hf _
    (unit_estimate hC hBW.basic hA hSt hP) hBW k hk D _ b ε t hs hp
    (fun c X Z _ => selected_unit_four hC c (T c) b X Z k hSt hP hc (hExc c))
    (joint_unit quadricDeltaStarInvariantPair 24 hC T (fun a v => localFour v a)
      (fun v => invFour ∘ castIntegral v 20) QuadricWeilCalibration.sectionJacobian 4 k hlocal hSt hP hc hExc)
    (hM b hs.positive)

include hW hA hS hred hI hf hBW D hlocal in
theorem cell_upper_four (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c)
    (hM : ∀ b, 0 < b → RetainedModelsFour hC (fun X E => ind (actualCellInside R H Γ i X E)) T b) :
    OneSidedRank.RawUpper hC 4 (fun X E => ind (actualCellInside R H Γ i X E)) := by
  obtain ⟨k,hk,hc,hp,b,ε,t,hs⟩ := window_precision_four (K:=K) (CubicPoint.cubicCellPrecision R H Γ i hR)
  exact layered_upper_four hC _ T hW (fun X E => by unfold ind; split <;> simp)
    hA hS hred hI C hf _ (cell_estimate hC R H Γ i hR hBW.basic hA) hBW k hk D _
    b ε t hs hp (fun c X Z hX => selected_cell_four hC c (T c) b X Z k R H Γ i hR hc (hT c) hX)
    (joint_cell quadricDeltaStarInvariantPair 24 hC T (fun a v => localFour v a)
      (fun v => invFour ∘ castIntegral v 20) QuadricWeilCalibration.sectionJacobian 4 k hlocal R H Γ i hR hc hT)
    (hM b hs.positive)

end SelmerRank.HigherRecord
