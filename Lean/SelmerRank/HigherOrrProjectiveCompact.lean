import SelmerRank.HigherOrrProjective
import SelmerRank.ProjectiveLinearDescent

/-! Norm identities for arbitrary projective representatives of the
compact factor, allowing an arbitrary scalar in the lift. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField InfinitePlace Matrix MulOpposite
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] {n : ℕ} (v : InfinitePlace K)

theorem unitary_row_sum (g : GL (Fin n) v.Completion) (hg : g ∈ orrUnitaryGroup v n)
    (i : Fin n) : ∑ j, ‖g.val i j‖^2 = 1 := by
  let e := Completion.extensionEmbedding v
  let M := e.mapMatrix g.val
  have hu := (orr_unitary_mem v n g).mp hg
  have h : (M*Mᴴ) i i = ((∑ j, ‖M i j‖^2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,←starRingEnd_apply,RCLike.mul_conj]
    norm_cast
  rw [show M*Mᴴ = 1 from Unitary.mul_star_self_of_mem hu,one_apply_eq] at h
  have he : ∑ j, ‖M i j‖^2 = 1 := by exact_mod_cast h.symm
  refine (Finset.sum_congr rfl fun j _ => ?_).trans he
  change ‖g.val i j‖^2 = ‖e (g.val i j)‖^2
  rw [(Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _]

theorem unitary_column_sum (g : GL (Fin n) v.Completion) (hg : g ∈ orrUnitaryGroup v n)
    (i : Fin n) : ∑ j, ‖g.val j i‖^2 = 1 := by
  rw [←unitary_row_sum v g⁻¹ ((orrUnitaryGroup v n).inv_mem hg) i]
  exact Finset.sum_congr rfl fun j _ => by rw [orr_unitary_norm v n g hg]

theorem unitary_det_norm (g : GL (Fin n) v.Completion) (hg : g ∈ orrUnitaryGroup v n) :
    ‖g.val.det‖ = 1 := by
  let e := Completion.extensionEmbedding v
  have hu := (orr_unitary_mem v n g).mp hg
  have h := congrArg norm (Matrix.det_of_mem_unitary hu).2
  rw [norm_mul,norm_star,norm_one] at h
  have he : ‖(e.mapMatrix g.val).det‖ = 1 := by
    nlinarith [norm_nonneg (e.mapMatrix g.val).det]
  rw [←RingHom.map_det,(Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _] at he
  exact he


theorem projective_norms (x : (PGL(Fin n,v.Completion))ᵐᵒᵖ)
    (hx : x ∈ (orrUnitaryGroup v n).map projectiveTranspose)
    (A : GL (Fin n) v.Completion) (hA : x = op (ProjGenLinGroup.mk A)) :
    ∃ z : ℝ, ‖A.val.det‖ = z^n ∧ ∀ i,
      (∑ j, ‖A.val i j‖^2) = z^2 ∧ (∑ j, ‖A.val j i‖^2) = z^2 := by
  obtain ⟨g,hg,rfl⟩ := hx
  have hm : ProjGenLinGroup.mk (dualGL n g)⁻¹ = ProjGenLinGroup.mk A := op_injective hA
  obtain ⟨u,rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hm
  refine ⟨‖u.val‖,?_,fun i => ⟨?_,?_⟩⟩
  · rw [Units.val_mul,det_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
      det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
    change ‖g.val.transpose.det‖ * _ = _
    rw [det_transpose,unitary_det_norm v g hg,one_mul]
  · simp only [generalLinear_right_scalar_entry,norm_mul,mul_pow,←Finset.mul_sum]
    change ‖u.val‖^2 * (∑ j, ‖g.val j i‖^2) = _
    rw [unitary_column_sum v g hg,mul_one]
  · simp only [generalLinear_right_scalar_entry,norm_mul,mul_pow,←Finset.mul_sum]
    change ‖u.val‖^2 * (∑ j, ‖g.val i j‖^2) = _
    rw [unitary_row_sum v g hg,mul_one]

end SelmerRank.HigherRecord
