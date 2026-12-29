import SelmerRank.QuarticChartFamily
import SelmerRank.QuarticProjectiveTopology
import Mathlib.Topology.Algebra.Field

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups Topology

namespace SelmerRank
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

omit [CharZero F] in
theorem quarticCoefficientGLAction_continuous :
    Continuous (fun z : GL (Fin 2) F×(Fin 5→F)=>
      ((BinaryQuartic.ofCoeffs z.2).transform z.1.val).coeffs) := by
  have hv : Continuous (fun z : GL (Fin 2) F×(Fin 5→F)=>z.1.val) :=
    Units.continuous_val.comp continuous_fst
  have hentry (i j : Fin 2) : Continuous (fun z : GL (Fin 2) F×(Fin 5→F)=>z.1.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hv)
  have hd : Continuous (fun z : GL (Fin 2) F×(Fin 5→F)=>z.1.val.det⁻¹) := by
    apply Continuous.inv₀ _ (fun z=>z.1.det_ne_zero)
    simp only [Matrix.det_fin_two]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp only [BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,
      BinaryQuartic.ofCoeffs,BinaryQuartic.coeffs] <;>
    fun_prop

/-- The actual projective action is continuous in the five coefficient
coordinates and in the quotient topology on PGL. -/
theorem quarticCoefficientProjectiveAction_continuous :
    Continuous (fun z : (PGL(Fin 2,F))ᵐᵒᵖ×(Fin 5→F)=>
      (z.1 • BinaryQuartic.ofCoeffs z.2).coeffs) := by
  let p : GL (Fin 2) F→(PGL(Fin 2,F))ᵐᵒᵖ := fun g=>op (ProjGenLinGroup.mk g)
  have hp : IsOpenQuotientMap p := {
    continuous := MulOpposite.opHomeomorph.continuous_toFun.comp projectiveGL_mk_continuous
    surjective := MulOpposite.op_surjective.comp ProjGenLinGroup.mk_surjective
    isOpenMap := MulOpposite.opHomeomorph.isOpenMap.comp projectiveGL_mk_isOpenMap }
  apply (hp.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
  change Continuous (fun z : GL (Fin 2) F×(Fin 5→F)=>
    (op (ProjGenLinGroup.mk z.1) • BinaryQuartic.ofCoeffs z.2).coeffs)
  simp_rw [quarticProjective_smul_mk]
  exact quarticCoefficientGLAction_continuous

theorem quarticCoefficientProjectiveAction_continuous_fixed (f : BinaryQuartic F) :
    Continuous (fun g : (PGL(Fin 2,F))ᵐᵒᵖ=>(g • f).coeffs) := by
  let p : (PGL(Fin 2,F))ᵐᵒᵖ→(PGL(Fin 2,F))ᵐᵒᵖ×(Fin 5→F) := fun g=>(g,f.coeffs)
  have hp : Continuous p := continuous_id.prodMk continuous_const
  have h := quarticCoefficientProjectiveAction_continuous.comp hp
  simpa only [Function.comp_def,p,BinaryQuartic.ofCoeffs_coeffs] using h

omit [CharZero F] in
theorem quarticNormalizedInvariantPair_continuous :
    Continuous (fun x : Fin 5→F=>quarticNormalizedInvariantPair (BinaryQuartic.ofCoeffs x)) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp [quarticNormalizedInvariantPair,BinaryQuartic.normalizedA,BinaryQuartic.normalizedB,
      BinaryQuartic.I,BinaryQuartic.J,BinaryQuartic.ofCoeffs] <;>
    fun_prop

end SelmerRank
