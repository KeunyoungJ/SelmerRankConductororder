import SelmerRank.QuarticChartFamily
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Matrix Set
open scoped Classical ENNReal

namespace SelmerRank

theorem complexContinuousLinearMap_realDet {ι : Type} [Fintype ι]
    (L : (ι→ℂ)→L[ℂ](ι→ℂ)) :
    (L.restrictScalars ℝ).det=‖L.det‖^2 := by
  simp only [ContinuousLinearMap.det,ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq]

theorem quarticRealChart_jacobian (m : QuarticChartFamily ℝ) (x : QuarticChartAxis→ℝ)
    (G H : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.det≠0) (hH : H.det≠0)
    (hx : quarticChartDen x≠0) :
    ∃ L : (QuarticChartAxis→ℝ)→L[ℝ](QuarticChartAxis→ℝ),
      HasFDerivAt (m.chart G H) L x ∧
      |L.det|=3072*‖quarticChartDen x‖⁻¹^2*‖m.jac (x ∘ Sum.inr)‖ := by
  obtain ⟨L,hL,he⟩ := m.chart_derivative x G H hG hH hx
  refine ⟨L,hL.hasFDerivAt,?_⟩
  rw [he,abs_mul,abs_mul,abs_pow,abs_inv]
  norm_num [Real.norm_eq_abs]

theorem quarticComplexChart_realJacobian (m : QuarticChartFamily ℂ) (x : QuarticChartAxis→ℂ)
    (G H : Matrix (Fin 2) (Fin 2) ℂ) (hG : G.det≠0) (hH : H.det≠0)
    (hx : quarticChartDen x≠0) :
    ∃ L : (QuarticChartAxis→ℂ)→L[ℝ](QuarticChartAxis→ℂ),
      HasFDerivAt (m.chart G H) L x ∧
      |L.det|=3072^2*‖quarticChartDen x‖⁻¹^4*‖m.jac (x ∘ Sum.inr)‖^2 := by
  obtain ⟨L,hL,he⟩ := m.chart_derivative x G H hG hH hx
  refine ⟨L.restrictScalars ℝ,hL.hasFDerivAt.restrictScalars ℝ,?_⟩
  rw [complexContinuousLinearMap_realDet,abs_of_nonneg (sq_nonneg _),he,norm_mul,norm_mul,norm_pow,norm_inv]
  norm_num
  ring

theorem quarticRealChart_haar (m : QuarticChartFamily ℝ)
    (G H : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.det≠0) (hH : H.det≠0)
    (S : Set (QuarticChartAxis→ℝ)) (hS : MeasurableSet S)
    (hden : ∀ x∈S,quarticChartDen x≠0) (hinj : InjOn (m.chart G H) S)
    (μ : Measure (QuarticChartAxis→ℝ)) [μ.IsAddHaarMeasure] :
    Measure.map (m.chart G H) ((μ.restrict S).withDensity (fun x=>
      ENNReal.ofReal (3072*‖quarticChartDen x‖⁻¹^2*‖m.jac (x ∘ Sum.inr)‖))) =
      μ.restrict (m.chart G H '' S) := by
  choose L hL hdet using fun x (hx : x∈S)=>
    quarticRealChart_jacobian m x G H hG hH (hden x hx)
  let D (x : QuarticChartAxis→ℝ) := if hx : x∈S then L x hx else 0
  have hD (x : QuarticChartAxis→ℝ) (hx : x∈S) : HasFDerivWithinAt (m.chart G H) (D x) S x := by
    simpa [D,hx] using (hL x hx).hasFDerivWithinAt (s:=S)
  have he : (fun x=>ENNReal.ofReal |(D x).det|) =ᵐ[μ.restrict S]
      fun x=>ENNReal.ofReal (3072*‖quarticChartDen x‖⁻¹^2*‖m.jac (x ∘ Sum.inr)‖) :=
    (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall fun x hx=>by
      simp only [D,dite_eq_left hx,hdet x hx])
  rw [←withDensity_congr_ae he]
  exact map_withDensity_abs_det_fderiv_eq_addHaar μ hS.nullMeasurableSet hD hinj

theorem quarticComplexChart_haar (m : QuarticChartFamily ℂ)
    (G H : Matrix (Fin 2) (Fin 2) ℂ) (hG : G.det≠0) (hH : H.det≠0)
    (S : Set (QuarticChartAxis→ℂ)) (hS : MeasurableSet S)
    (hden : ∀ x∈S,quarticChartDen x≠0) (hinj : InjOn (m.chart G H) S)
    (μ : Measure (QuarticChartAxis→ℂ)) [μ.IsAddHaarMeasure] :
    Measure.map (m.chart G H) ((μ.restrict S).withDensity (fun x=>
      ENNReal.ofReal (3072^2*‖quarticChartDen x‖⁻¹^4*‖m.jac (x ∘ Sum.inr)‖^2))) =
      μ.restrict (m.chart G H '' S) := by
  choose L hL hdet using fun x (hx : x∈S)=>
    quarticComplexChart_realJacobian m x G H hG hH (hden x hx)
  let D (x : QuarticChartAxis→ℂ) := if hx : x∈S then L x hx else 0
  have hD (x : QuarticChartAxis→ℂ) (hx : x∈S) : HasFDerivWithinAt (m.chart G H) (D x) S x := by
    simpa [D,hx] using (hL x hx).hasFDerivWithinAt (s:=S)
  have he : (fun x=>ENNReal.ofReal |(D x).det|) =ᵐ[μ.restrict S]
      fun x=>ENNReal.ofReal (3072^2*‖quarticChartDen x‖⁻¹^4*‖m.jac (x ∘ Sum.inr)‖^2) :=
    (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall fun x hx=>by
      simp only [D,dite_eq_left hx,hdet x hx])
  rw [←withDensity_congr_ae he]
  exact map_withDensity_abs_det_fderiv_eq_addHaar μ hS.nullMeasurableSet hD hinj

end SelmerRank
