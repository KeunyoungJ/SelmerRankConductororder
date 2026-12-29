import SelmerRank.QuadricWeilBeta
import SelmerRank.PfaffianWeilBeta

/-! Archimedean inversion from adelic inversion by taking the integral
finite slice. This applies to every window, including asymmetric ones. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4500
set_option Elab.async false
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField Topology ENNReal Pointwise

namespace SelmerRank
open QuarticPoint (WeilPGL2Input)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

theorem WeilBeta.archMeasure_inv {A B : Type} [Group A] [Group B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableInv A]
    {μ ν : Measure (A × B)} {c : ℝ≥0∞} (h : μ = c • ν) (hc : c ≠ 0) (hf : c ≠ ⊤)
    (hi : MeasurePreserving (fun x => x⁻¹) μ μ) (U : Subgroup B) :
    (WeilBeta.archMeasure ν U).IsInvInvariant := by
  let : MeasurableInv (A × B) := ⟨hi.measurable⟩
  let : μ.IsInvInvariant := ⟨hi.map_eq⟩
  constructor
  ext S hS
  rw [Measure.inv_apply,WeilBeta.archMeasure_apply _ _ (show MeasurableSet S⁻¹ from measurable_inv hS),
    WeilBeta.archMeasure_apply _ _ hS]
  have he : (S ×ˢ (U : Set B))⁻¹ = S⁻¹ ×ˢ (U : Set B) := by
    ext x
    exact and_congr Iff.rfl U.inv_mem_iff
  have hm := μ.measure_inv (S ×ˢ (U : Set B))
  rw [he,h,Measure.smul_apply,Measure.smul_apply] at hm
  exact (ENNReal.mul_right_inj hc hf).mp hm

variable {K : Type} [Field K] [NumberField K]

namespace QuadricWeilBeta
open QuadricWeilAdeles QuadricWeilTopology QuadricWeilMeasure
theorem gauge_inv (hW : WeilPGL2Input K) (W : Set (Arch K)) :
    gauge K W⁻¹ = gauge K W := by
  let := group_borel_global (K:=K)
  let : (gauge K).IsInvInvariant := WeilBeta.archMeasure_inv (measure_eq (K:=K))
    factor_nonzero factor_finite (measure_inv hW) (quotientU K)
  exact (gauge K).measure_inv W
end QuadricWeilBeta

namespace PfaffianWeilBeta
open PfaffianWeilAdeles PfaffianWeilTopology PfaffianWeilFive
theorem gauge_inv (hW : WeilPGL2Input K) (W : Set (Arch K)) :
    gauge K W⁻¹ = gauge K W := by
  let := group_borel_global (K:=K)
  let : (gauge K).IsInvInvariant := WeilBeta.archMeasure_inv (measure_factor (K:=K))
    factor_nonzero factor_finite (measure_inv hW) (quotientU K)
  exact (gauge K).measure_inv W
end PfaffianWeilBeta
end SelmerRank
