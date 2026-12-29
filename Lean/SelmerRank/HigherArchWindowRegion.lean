import SelmerRank.HigherArchWindowLayer
import SelmerRank.HigherPivotCompact

/-! The rescaled section and the outer translation each act by a
linear map on the real coordinate space. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory NumberField Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilLattice WeilPairAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper completionCharZero
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {G T : Type} [Group G] [MulAction G (Vectors K d)]

def sectionImage (S : OrbitSections K d) (D : Set (ArchPair K)) :=
  (fun p => vectorCoords (sectionAt S p)) '' D

theorem branch_region (S : OrbitSections K d) (h g : T → G) (W : Set G)
    (D : T → Set (ArchPair K)) (j : ℕ)
    (hS : UniformRegion (fun t => sectionImage S (D t)))
    (hP : UniformRegion (fun _ : Unit => {z : WindowArgs K d | (j:ℕ∞) ≤
      {w ∈ W | z.1 = vectorCoords (w • tupleEquiv d K z.2)}.encard}))
    (hlin : ∀ u : G, ∃ e : (Index d K → ℝ) ≃L[ℝ] (Index d K → ℝ),
      MeasurePreserving e volume volume ∧
      ∀ x : Vectors K d, e (vectorCoords x) = vectorCoords (u • x)) :
    UniformRegion (fun t => branchWindow S (h t) (g t) W (D t) j) := by
  choose e _ he using hlin
  let f := (LinearMap.id (R:=ℝ) (M:=Index d K → ℝ)).prodMap (coords d K).symm.toLinearMap
  have hR := (hP.reindex (fun _ : T => ())).preimage f
  have hY := hS.linear_image (fun t => (e (h t)).toLinearMap)
  have hB := (hR.cut_image hY).linear_image (fun t => (e (g t)).toLinearMap)
  convert hB using 1
  funext t
  ext x
  constructor
  · rintro ⟨z,hz,hw⟩
    let r := h t • sectionAt S z
    refine ⟨(e (g t)).symm x,?_,(e (g t)).apply_symm_apply x⟩
    refine ⟨vectorCoords r,⟨vectorCoords (sectionAt S z),⟨z,hz,rfl⟩,he _ _⟩,?_⟩
    change (j:ℕ∞) ≤ {w ∈ W | (e (g t)).symm x =
      vectorCoords (w • tupleEquiv d K ((coords d K).symm (vectorCoords r)))}.encard
    simp only [vectorCoords,ContinuousLinearEquiv.symm_apply_apply,Equiv.apply_symm_apply]
    refine hw.trans (encard_le_encard (fun w h => ⟨h.1,?_⟩))
    exact (e (g t)).symm_apply_eq.mpr (h.2.trans (he _ _).symm)
  · rintro ⟨y,⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,hw⟩,rfl⟩
    refine ⟨z,hz,?_⟩
    change (j:ℕ∞) ≤ {w ∈ W | y = vectorCoords (w • tupleEquiv d K
      ((coords d K).symm (e (h t) (vectorCoords (sectionAt S z)))))}.encard at hw
    rw [he] at hw
    simp only [vectorCoords,ContinuousLinearEquiv.symm_apply_apply,Equiv.apply_symm_apply] at hw
    refine hw.trans (encard_le_encard (fun w h => ⟨h.1,?_⟩))
    exact (congrArg (e (g t)) h.2).trans (he _ _)


theorem window_four_region (h : T → BranchFour K → QuadricWeilBeta.Arch K)
    (g : T → QuadricWeilBeta.Arch K) (D : T → Set (ArchPair K))
    (hS : ∀ s : BranchFour K, UniformRegion (fun t =>
      sectionImage (sectionsFour s.1 s.2) (signBase (D t) s.1))) (j : LayerFour K) :
    UniformRegion (fun t => windowFour (h t) (g t) (pivotWindow (fun v => four v.Completion) 0) (D t) j) :=
  branch_region (sectionsFour j.1.1 j.1.2) (fun t => h t j.1) g (pivotWindow (fun v : InfinitePlace K => four v.Completion) 0)
    (fun t => signBase (D t) j.1.1) (j.2.val+1) (hS j.1) (pivot_layer_four (K:=K) (j.2.val+1)) output_four_linear

theorem window_five_region (h g : T → PfaffianWeilBeta.Arch K)
    (D : T → Set (ArchPair K))
    (hS : UniformRegion (fun t => sectionImage (sectionsFive K) (D t))) (j : LayerFive K) :
    UniformRegion (fun t => windowFive (h t) (g t) (pivotWindow (fun v => five v.Completion) 0) (D t) j) :=
  branch_region (sectionsFive K) h g (pivotWindow (fun v : InfinitePlace K => five v.Completion) 0) D (j.val+1) hS (pivot_layer_five (K:=K) (j.val+1)) output_five_linear

end SelmerRank.HigherSiegel
