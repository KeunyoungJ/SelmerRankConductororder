import SelmerRank.HigherArchGaugeTranslate
import SelmerRank.HigherArchTransfer
import SelmerRank.HigherRealBox

/-! Represent an arbitrary group translate of the output chart through a
volume-preserving real linear map. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice HigherWeilRepresentation
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

theorem output_linear (A : Matrices d K) (h : ∀ v, ‖(A v).det‖ = 1) :
    ∃ e : (Index d K → ℝ) ≃L[ℝ] (Index d K → ℝ),
      MeasurePreserving e volume volume ∧
      ∀ x : Vectors K d, e (vectorCoords x) = vectorCoords (act A x) := by
  let R : RegularMatrix d K := ⟨A,fun v => norm_ne_zero_iff.mp ((h v).trans_ne one_ne_zero)⟩
  let e := (coords d K).symm.trans ((matrixEquiv R).trans (coords d K))
  have hm : MeasurePreserving (matrixEquiv R) volume volume := by
    refine ⟨(matrixEquiv R).continuous.measurable,?_⟩
    rw [matrixEquiv_map,show HigherWeilLattice.modulus R.val = 1 by simp [HigherWeilLattice.modulus,R,h],inv_one,ENNReal.ofReal_one,one_smul]
  refine ⟨e,?_,fun x => ?_⟩
  · have hc := coords_measurePreserving (m:=d) (K:=K)
    have hi : MeasurePreserving (coords d K).symm volume volume :=
      ⟨(coords d K).symm.continuous.measurable, by
        rw [←hc.map_eq,Measure.map_map (coords d K).symm.continuous.measurable hc.measurable,
          show (coords d K).symm ∘ (coords d K) = id from funext (coords d K).symm_apply_apply,
          Measure.map_id]⟩
    exact (hc.comp hm).comp hi
  · simp only [e,ContinuousLinearEquiv.trans_apply,vectorCoords,ContinuousLinearEquiv.symm_apply_apply]
    apply congrArg (coords d K)
    apply (tupleEquiv d K).injective
    rw [Equiv.apply_symm_apply]
    exact (operator_apply A _).trans (congrArg (act A) ((tupleEquiv d K).apply_symm_apply x))

theorem output_four_linear (g : QuadricWeilBeta.Arch K) :
    ∃ e : (Index 20 K → ℝ) ≃L[ℝ] (Index 20 K → ℝ),
      MeasurePreserving e volume volume ∧
      ∀ x : Vectors K 20, e (vectorCoords x) = vectorCoords (g • x) := by
  obtain ⟨e,hm,he⟩ := output_linear (fun v => actFour v (g v)) (fun v => four_det _)
  exact ⟨e,hm,fun x => by rw [archActionFour_smul]; exact he x⟩

theorem output_five_linear (g : PfaffianWeilBeta.Arch K) :
    ∃ e : (Index 50 K → ℝ) ≃L[ℝ] (Index 50 K → ℝ),
      MeasurePreserving e volume volume ∧
      ∀ x : Vectors K 50, e (vectorCoords x) = vectorCoords (g • x) := by
  obtain ⟨e,hm,he⟩ := output_linear (fun v => actFive v (g v)) (fun v => five_det _)
  exact ⟨e,hm,fun x => by rw [archActionFive_smul]; exact he x⟩

end SelmerRank.HigherSiegel
