import SelmerRank.QuarticProjectiveInvolution

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open Matrix Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

theorem matrix2_cayleyHamilton (M : Matrix (Fin 2) (Fin 2) F) :
    M*M-M.trace • M= -M.det • (1:Matrix (Fin 2) (Fin 2) F) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace_fin_two,Matrix.det_fin_two] <;> ring

theorem projectiveGL_eq_one_of_trace_sq_one (g : GL (Fin 2) F)
    (ht : g.val.trace≠0) (hs : (ProjGenLinGroup.mk g)^2=1) : ProjGenLinGroup.mk g=1 := by
  have h : g*g∈Subgroup.center (GL (Fin 2) F) := by
    apply (QuotientGroup.eq_one_iff (g*g)).mp
    change ProjGenLinGroup.mk (g*g)=1
    rwa [map_mul,←pow_two]
  obtain ⟨a,ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp h
  change Matrix.scalar (Fin 2) a=g.val*g.val at ha
  have hCH := matrix2_cayleyHamilton g.val
  have hscalar : g.val=Matrix.scalar (Fin 2) ((a+g.val.det)/g.val.trace) := by
    apply Matrix.ext
    intro i j
    have he := congrArg (fun X : Matrix (Fin 2) (Fin 2) F=>X i j) hCH
    rw [←ha,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.smul_apply,smul_eq_mul] at he
    have h₀ : Matrix.scalar (Fin 2) a i j=if i=j then a else 0 := by simp [Matrix.scalar_apply,Matrix.diagonal_apply]
    rw [h₀,Matrix.one_apply] at he
    rw [Matrix.scalar_apply,Matrix.diagonal_apply]
    by_cases hij : i=j
    · simp only [ite_eq_left hij,mul_one] at he ⊢
      rw [eq_div_iff ht]
      linear_combination -he
    · simp only [ite_eq_right hij,zero_sub,mul_zero,neg_eq_zero,mul_eq_zero,ht,false_or] at he
      simpa [hij] using he
  change (g : GL (Fin 2) F ⧸ Subgroup.center _)=1
  apply (QuotientGroup.eq_one_iff g).mpr
  exact GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr ⟨_,hscalar.symm⟩

end SelmerRank
