import SelmerRank.QuadricTangentTransport
import SelmerRank.QuadricSectionJacobian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! Comparison of the actual SL chart and the integral double-pivot
section of the determinant kernel modulo the scalar torus. Matrix pairs
here are in chart order (span, congruence), which agrees with group order. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 3200
set_option Elab.async false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank.QuadricWeilTangent

variable {R : Type} [CommRing R]

abbrev Mat₂ (R : Type) := Matrix (Fin 2) (Fin 2) R
abbrev Mat (R : Type) := Matrix (Fin 4) (Fin 4) R
abbrev Pair (R : Type) := Mat₂ R × Mat R
abbrev Ind := SLChartIndex 1 ⊕ SLChartIndex 3

def chart (j : Fin 18) : Pair R :=
  (chartSpanDirection (quadricChartIndex.symm j),chartCongruenceDirection (quadricChartIndex.symm j))

def pivot : Pair R := (Matrix.single 0 0 (-1),Matrix.single 0 0 1)
def center : Pair R := ((-2 : R) • (1 : Mat₂ R),1)
def defect : Pair R := (4:R) • pivot - center

def mark : Pair R →ₗ[R] R where
  toFun z := z.2 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slice : Pair R →ₗ[R] Pair R :=
  LinearMap.id - mark.smulRight pivot

def restore : Pair R →ₗ[R] Pair R :=
  LinearMap.id - ((Matrix.traceLinearMap (Fin 4) R R).comp (LinearMap.snd R (Mat₂ R) (Mat R))).smulRight pivot

def dχ (z : Pair R) := z.1.trace + z.2.trace

theorem trace_pivot : (pivot (R:=R)).1.trace = -1 ∧ (pivot (R:=R)).2.trace = 1 := by
  simp [pivot]

theorem trace_center : (center (R:=R)).1.trace = -4 ∧ (center (R:=R)).2.trace = 4 := by
  norm_num [center,Matrix.trace_smul,Matrix.trace_one]

theorem mark_pivot : mark (pivot (R:=R)) = 1 := by
  change (pivot (R:=R)).2 0 0 = 1
  simp [pivot]
theorem mark_center : mark (center (R:=R)) = 1 := by
  change (1 : Mat R) 0 0 = 1
  simp

theorem trace_defect : (defect (R:=R)).1.trace = 0 ∧ (defect (R:=R)).2.trace = 0 := by
  simp only [defect,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,Matrix.trace_sub,
    Matrix.trace_smul,trace_pivot.1,trace_pivot.2,trace_center.1,trace_center.2,smul_eq_mul]
  constructor <;> ring

theorem mark_defect : mark (defect (R:=R)) = 3 := by
  rw [defect,map_sub,map_smul,mark_pivot,mark_center,smul_eq_mul]
  ring

theorem slice_apply (z : Pair R) : slice z = z - mark z • pivot := rfl
theorem restore_apply (z : Pair R) : restore z = z - z.2.trace • pivot := rfl

theorem slice_valid (z : Pair R) (h₁ : z.1.trace = 0) (h₂ : z.2.trace = 0) :
    mark (slice z) = 0 ∧ dχ (slice z) = 0 ∧ restore (slice z) = z := by
  have ht : (slice z).2.trace = -mark z := by
    simp [slice_apply,Matrix.trace_sub,Matrix.trace_smul,trace_pivot.2,h₂]
  refine ⟨?_,?_,?_⟩
  · rw [slice_apply,map_sub,map_smul,mark_pivot,smul_eq_mul,mul_one,sub_self]
  · rw [dχ,ht]
    simp only [slice_apply,Prod.fst_sub,Prod.smul_fst,Matrix.trace_sub,Matrix.trace_smul,
      trace_pivot.1,h₁,smul_eq_mul]
    ring
  · rw [restore_apply,ht,neg_smul,sub_neg_eq_add,slice_apply,sub_add_cancel]

theorem restore_valid (z : Pair R) (h₁ : mark z = 0) (h₂ : dχ z = 0) :
    (restore z).1.trace = 0 ∧ (restore z).2.trace = 0 ∧ slice (restore z) = z := by
  have hm : mark (restore z) = -z.2.trace := by
    rw [restore_apply,map_sub,map_smul,mark_pivot,smul_eq_mul,mul_one,h₁,zero_sub]
  refine ⟨?_,?_,?_⟩
  · simp only [restore_apply,Prod.fst_sub,Prod.smul_fst,Matrix.trace_sub,Matrix.trace_smul,
      trace_pivot.1,smul_eq_mul]
    unfold dχ at h₂
    linear_combination h₂
  · simp [restore_apply,Matrix.trace_sub,Matrix.trace_smul,trace_pivot.2]
  · rw [slice_apply,hm,neg_smul,sub_neg_eq_add,restore_apply,sub_add_cancel]

theorem slice_defect : slice (defect (R:=R)) = pivot - center := by
  rw [slice_apply,mark_defect,defect]
  module

theorem chart_trace (i : Fin 18) : (chart (R:=R) i).1.trace = 0 ∧ (chart (R:=R) i).2.trace = 0 := by
  unfold chart
  cases quadricChartIndex.symm i <;> simp [chartSpanDirection,chartCongruenceDirection,
    slChartTangent_trace_zero]

theorem chart_span (z : Pair R) (h₁ : z.1.trace = 0) (h₂ : z.2.trace = 0) :
    ∃ c : Fin 18 → R, ∑ j, c j • chart j = z := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (slChartTangent_span (s:=1) z.1 h₁)
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (slChartTangent_span (s:=3) z.2 h₂)
  refine ⟨fun j => Sum.elim c d (quadricChartIndex.symm j),?_⟩
  rw [← Equiv.sum_comp quadricChartIndex,Fintype.sum_sum_type]
  apply Prod.ext <;> simp [-Fintype.sum_sum_type,chart,chartSpanDirection,chartCongruenceDirection,Prod.fst_sum,Prod.snd_sum,hc,hd]

theorem chart_independent : LinearIndependent R (chart (R:=R)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  rw [← Equiv.sum_comp quadricChartIndex,Fintype.sum_sum_type] at hc
  have hf := congrArg Prod.fst hc
  have hs := congrArg Prod.snd hc
  simp [-Fintype.sum_sum_type,chart,chartSpanDirection,chartCongruenceDirection,Prod.fst_sum,Prod.snd_sum] at hf hs
  obtain ⟨i,rfl⟩ := quadricChartIndex.surjective j
  cases i with
  | inl i => exact Fintype.linearIndependent_iff.mp (slChartTangent_independent (s:=1) (R:=R)) (fun l => c (quadricChartIndex (Sum.inl l))) hf i
  | inr i => exact Fintype.linearIndependent_iff.mp (slChartTangent_independent (s:=3) (R:=R)) (fun l => c (quadricChartIndex (Sum.inr l))) hs i

theorem slice_span (z : Pair R) (h₁ : mark z = 0) (h₂ : dχ z = 0) :
    ∃ c : Fin 18 → R, ∑ j, c j • slice (chart j) = z := by
  obtain ⟨hx,hy,hz⟩ := restore_valid z h₁ h₂
  obtain ⟨c,hc⟩ := chart_span _ hx hy
  refine ⟨c,?_⟩
  rw [← hz,← hc,map_sum]
  simp only [map_smul]

theorem slice_independent : LinearIndependent R (fun i => slice (chart (R:=R) i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have h := congrArg restore hc
  have he (i : Fin 18) : restore (slice (chart (R:=R) i)) = chart i :=
    (slice_valid _ (chart_trace i).1 (chart_trace i).2).2.2
  simp only [map_sum,map_smul,he,map_zero] at h
  exact Fintype.linearIndependent_iff.mp (chart_independent (R:=R)) c h

def correction (w : Fin 18 → R) : Matrix (Fin 18) (Fin 18) R :=
  1 + replicateCol Unit w * replicateRow Unit (fun i => mark (chart i))

theorem correction_det (w : Fin 18 → R) (hw : ∑ i, w i • chart (R:=R) i = defect) :
    (correction w).det = 4 := by
  have h := congrArg mark hw
  simp only [map_sum,map_smul,smul_eq_mul,mark_defect] at h
  rw [correction,det_one_add_replicateCol_mul_replicateRow,dotProduct_comm]
  change 1 + (∑ i, w i * mark (chart i)) = 4
  rw [h]
  ring

theorem correction_entry (w : Fin 18 → R) (i j : Fin 18) :
    correction w i j = (1 : Matrix (Fin 18) (Fin 18) R) i j + w i * mark (chart (R:=R) j) := by
  simp [correction,Matrix.mul_apply]

theorem correction_column (w : Fin 18 → R) (hw : ∑ i, w i • chart (R:=R) i = defect) (j : Fin 18) :
    (∑ i, correction w i j • slice (chart (R:=R) i)) = chart j - mark (chart (R:=R) j) • center (R:=R) := by
  have h := congrArg slice hw
  simp only [map_sum,map_smul,slice_defect] at h
  simp only [correction_entry,add_smul,Finset.sum_add_distrib,Matrix.one_apply,
    ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    mul_comm _ (mark (chart (R:=R) j)),mul_smul,← Finset.smul_sum,h]
  rw [slice_apply,smul_sub]
  abel

theorem transition :
    ∃ C : Matrix (Fin 18) (Fin 18) R, C.det = 4 ∧ ∀ j, (∑ i, C i j • slice (chart (R:=R) i)) =
      chart j - mark (chart (R:=R) j) • center (R:=R) := by
  obtain ⟨w,hw⟩ := chart_span (defect (R:=R)) trace_defect.1 trace_defect.2
  exact ⟨correction w,correction_det w hw,correction_column w hw⟩

/-- Index of the actual central-normalized chart transition in integral
quotient coordinates, with the columns in the original chart order. -/
theorem integral_index :
    ∃ C : Matrix (Fin 18) (Fin 18) ℤ,
      (∀ j, (∑ i, C i j • slice (chart (R:=ℤ) i)) =
        chart j - mark (chart (R:=ℤ) j) • center (R:=ℤ)) ∧
      Nat.card ((Fin 18 → ℤ) ⧸ LinearMap.range C.toLin') = 4 := by
  obtain ⟨C,hC,he⟩ := transition (R:=ℤ)
  refine ⟨C,he,?_⟩
  have hd : LinearMap.det C.toLin' = 4 := by rw [LinearMap.det_toLin',hC]
  have hi : Function.Injective C.toLin' := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hn
    have h := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn
    rw [hd] at h
    norm_num at h
  let e := LinearEquiv.ofInjective C.toLin' hi
  rw [← Submodule.natAbs_det_equiv _ e]
  change (LinearMap.det C.toLin').natAbs = 4
  rw [hd]
  rfl

open TrivSqZeroExt
local notation "D" => TrivSqZeroExt R R

theorem tangent_det {m : ℕ} (X : Matrix (Fin m) (Fin m) R) :
    (dualMatrix 1 X).det = (1 + inr X.trace : D) := by
  rw [← dualMatrix_perturb,Matrix.det_one_add_smul]
  have hs : (inr (1:R) : D)^2 = 0 := by simp [pow_two]
  rw [hs,mul_zero,add_zero,← AddMonoidHom.map_trace]
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul]

theorem tangent_character (z : Pair R) :
    (dualMatrix 1 z.1).det * (dualMatrix 1 z.2).det = (1 + inr (dχ z) : D) := by
  rw [tangent_det,tangent_det]
  apply TrivSqZeroExt.ext <;> simp [dχ,TrivSqZeroExt.snd_mul,add_comm]

section Action
variable {k : Type} [Field k]

def vec (a : Fin 20 → k) (z : Pair k) := quadricTangentVector a z.1 z.2

theorem vec_sum {ι : Type} [Fintype ι] (a : Fin 20 → k) (c : ι → k) (z : ι → Pair k) :
    vec a (∑ i, c i • z i) = ∑ i, c i • vec a (z i) := by
  funext i
  simp only [vec,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  change matrixSpanTangent (quadricMatrixTensor a) _ _ _ _ _ = _
  rw [matrixSpanTangent_sum]
  rfl

theorem vec_center (a : Fin 20 → k) : vec a center = 0 := by
  funext i
  change matrixSpanTangent (quadricMatrixTensor a) _ _ _ _ _ = 0
  simp [matrixSpanTangent,center,Matrix.one_apply,Finset.sum_add_distrib]
  ring

theorem vec_mod (a : Fin 20 → k) (z : Pair k) (t : k) : vec a (z - t • center) = vec a z := by
  have h := vec_sum a ![1,-t] ![z,center]
  simpa [Fin.sum_univ_two,vec_center,sub_eq_add_neg] using h

def quotientTangent (a : Fin 20 → k) : Matrix (Fin 20) (Fin 18) k :=
  Matrix.of fun i j => vec a (slice (chart j)) i

theorem vec_chart (a : Fin 20 → k) (i : Fin 20) (j : Fin 18) :
    vec a (chart j) i = quadricTangentMatrix a i j := by
  have h := congrFun (quadricTangentMatrix_column a (quadricChartIndex.symm j)) i
  rw [quadricChartIndex.apply_symm_apply] at h
  exact h.symm

theorem tangent_transition :
    ∃ C : Matrix (Fin 18) (Fin 18) k, C.det = 4 ∧
      ∀ a : Fin 20 → k, quadricTangentMatrix a = quotientTangent a * C := by
  obtain ⟨C,hC,he⟩ := transition (R:=k)
  refine ⟨C,hC,fun a => Matrix.ext fun i j => ?_⟩
  have h := congrFun (vec_sum a (fun l => C l j) (fun l => slice (chart (R:=k) l))) i
  rw [he,vec_mod,vec_chart] at h
  rw [h,Matrix.mul_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem augment_det (a : Fin 20 → k) (U : Matrix (Fin 20) (Fin 2) k) :
    (quadricAugment (quadricTangentMatrix a) U).det =
      4 * (quadricAugment (quotientTangent a) U).det := by
  obtain ⟨C,hC,he⟩ := tangent_transition (k:=k)
  have hf : quadricAugment (quadricTangentMatrix a) U =
      quadricAugment (quotientTangent a) U * fromBlocks C 0 0 1 := by
    unfold quadricAugment
    rw [he,fromCols_mul_fromBlocks,Matrix.mul_one,Matrix.mul_zero,Matrix.mul_zero,add_zero,zero_add,
      Matrix.submatrix_mul _ C quadricAugmentIndex id id Function.bijective_id,Matrix.submatrix_id_id]
  rw [hf,det_mul,det_fromBlocks_zero₂₁,det_one,hC,mul_one,mul_comm]

/-- Passing from the SL coordinates to the integral quotient coordinates
divides the local action determinant by the local module of four. -/
theorem local_correction (v : k →*₀ ℝ) (h₄ : (4:k) ≠ 0)
    (a : Fin 20 → k) (U : Matrix (Fin 20) (Fin 2) k) :
    v (quadricAugment (quotientTangent a) U).det =
      v (quadricAugment (quadricTangentMatrix a) U).det / v 4 := by
  have hv : v 4 ≠ 0 := by
    intro h
    have e := map_mul v 4 (4⁻¹)
    rw [mul_inv_cancel₀ h₄,map_one,h,zero_mul] at e
    exact one_ne_zero e
  rw [augment_det,map_mul,mul_div_cancel_left₀ _ hv]

end Action

end SelmerRank.QuadricWeilTangent
