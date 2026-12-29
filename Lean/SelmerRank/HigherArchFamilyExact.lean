import SelmerRank.HigherArchLayerMass
import SelmerRank.HigherArchWindowExact

/-! A single family of windows on the full shell and on any of
the finite-label cuts, with the gauge normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilLattice WeilPairAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper completionCharZero
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K] {T : Type}

theorem family_exact_four (hW : WeilPGL2Input K) (h : T → BranchFour K → QuadricWeilBeta.Arch K)
    (g : T → QuadricWeilBeta.Arch K) (D : T → Set (ArchPair K))
    (hD : UniformRegion D) (hr : ∀ t, ∀ p ∈ D t, archRegular p) (hf : ∀ t, volume (D t) ≠ ⊤) :
    UniformRegion (fun z : T × LayerFour K => windowFour (h z.1) (g z.1) (pivotFour K) (D z.1) z.2) ∧
    ∀ t, ENNReal.ofReal (∑ j : LayerFour K, (branchCount j.1.1:ℝ)⁻¹ *
      volume.real (windowFour (h t) (g t) (pivotFour K) (D t) j)) =
        ENNReal.ofReal ((QuadricWeilBeta.gauge K (pivotFour K)).toReal *
          ‖HigherWeilLocalFactor.scalar QuadricWeilCalibration.sectionJacobian 4‖ ^ Module.finrank ℚ K) * volume (D t) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : BorelSpace (ArchPair K) := inferInstance
  have hA := actual_region_four h g D hD hr
  exact ⟨uniform_family _ hA,fun t => window_four_exact hW _ _ _ pivot_four.1 _ (hD.measurable t)
    (hr t) (hf t) (fun j => (hA j).measurable t)⟩

theorem family_exact_five (hW : WeilPGL2Input K)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD₀ : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit) (h g : T → PfaffianWeilBeta.Arch K)
    (D : T → Set (ArchPair K)) (hD : UniformRegion D)
    (hr : ∀ t, ∀ p ∈ D t, archRegular p) (hf : ∀ t, volume (D t) ≠ ⊤) :
    UniformRegion (fun z : T × LayerFive K => windowFive (h z.1) (g z.1) (pivotFive K) (D z.1) z.2) ∧
    ∀ t, ENNReal.ofReal (∑ j : LayerFive K, ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹ *
      volume.real (windowFive (h t) (g t) (pivotFive K) (D t) j)) =
        ENNReal.ofReal ((PfaffianWeilBeta.gauge K (pivotFive K)).toReal *
          ‖HigherWeilLocalFactor.scalar PfaffianWeilSection.sectionJacobian 5‖ ^ Module.finrank ℚ K) * volume (D t) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : BorelSpace (ArchPair K) := inferInstance
  have hA := actual_region_five h g D hD
  exact ⟨uniform_family _ hA,fun t => window_five_exact hW hInv hD₀ N₀ hB _ _ _ pivot_five.1 _ (hD.measurable t)
    (hr t) (hf t) (fun j => (hA j).measurable t)⟩

end SelmerRank.HigherSiegel

