import SelmerRank.HigherArchWeightExact
import SelmerRank.HigherArchParameterExact
import SelmerRank.HigherJointEquality
import SelmerRank.HigherLayeredUpperFour
import SelmerRank.HigherOrbitLayer

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticArchChart
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFour.finite
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))



theorem layer_finite {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    {d : ℕ} (A : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hA : ∀ v, Continuous (A v)) (g : Arch G) (W : Set (Arch G)) (hW : IsCompact W)
    (B : ℝ) (U : Set (Index d K → ℝ))
    (h : ∀ y ∈ U, ∃ z ∈ W, ∃ v : Vectors K d, (∀ u i, ‖v u i‖ ≤ B) ∧
      y = vectorCoords (action A g (action A z v))) : volume U ≠ ⊤ := by
  let f := fun p : Arch G × Vectors K d => vectorCoords (action A g (action A p.1 p.2))
  have hf : Continuous f := vector_coords_continuous.comp
    (action_joint A hA _ _ continuous_const (action_joint A hA _ _ continuous_fst continuous_snd))
  have hc := (hW.prod (vectors_compact (K:=K) (d:=d) B)).image hf
  exact ne_top_of_le_ne_top hc.measure_lt_top.ne (measure_mono (fun y hy => by
    obtain ⟨z,hz,v,hv,he⟩ := h y hy
    exact ⟨(z,v),⟨hz,hv⟩,he.symm⟩))

end SelmerRank.HigherRecord
