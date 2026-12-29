import SelmerRank.QuarticGlobalIntegralGroup
import SelmerRank.QuarticProjectiveAction
import Mathlib.Algebra.Group.Subgroup.MulOpposite

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

abbrev LocalQuarticPGL := (PGL(Fin 2,LocalField v))ᵐᵒᵖ

/-- Integral projective transformations in the right-action convention. -/
def localQuarticU : Subgroup (LocalQuarticPGL v) :=
  ((localProjectiveIntegralSubgroup v).map ProjGenLinGroup.mk).op

theorem localQuarticU_mem_mk (g : GL (Fin 2) (LocalField v)) :
    op (ProjGenLinGroup.mk g) ∈ localQuarticU v ↔ localProjectiveRightRel v 1 g.val := by
  change ProjGenLinGroup.mk g ∈ (localProjectiveIntegralSubgroup v).map ProjGenLinGroup.mk ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨a,ha,hag⟩
    obtain ⟨t,ht⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hag
    have hs : GeneralLinearGroup.scalar (Fin 2) t ∈ localProjectiveIntegralSubgroup v := by
      apply (localProjectiveRightRel_one_iff v _).mpr
      refine ⟨t.val,t.ne_zero,1,localGL2_one v,?_⟩
      rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply]
      ext i j
      simp [Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply]
    change g ∈ localProjectiveIntegralSubgroup v
    rw [←ht]
    exact (localProjectiveIntegralSubgroup v).mul_mem ha hs
  · intro h
    exact ⟨g,h,rfl⟩

theorem localQuarticU_rightRel (g h : GL (Fin 2) (LocalField v)) :
    QuotientGroup.rightRel (localQuarticU v) (op (ProjGenLinGroup.mk g))
      (op (ProjGenLinGroup.mk h)) ↔ localProjectiveRightRel v g.val h.val := by
  rw [QuotientGroup.rightRel_apply]
  have he : op (ProjGenLinGroup.mk h)*(op (ProjGenLinGroup.mk g))⁻¹ =
      op (ProjGenLinGroup.mk (g⁻¹*h)) := by
    rw [map_mul,map_inv,op_mul,op_inv]
  rw [he,localQuarticU_mem_mk]
  constructor
  · intro hm
    obtain ⟨z,hz,w,hw,hw'⟩ := (localProjectiveRightRel_one_iff v _).mp hm
    refine ⟨z,hz,w,hw,?_⟩
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (LocalField v)=>g.val*M) hw'
    change g.val*(g.inv*h.val)=g.val*(z•w) at hh
    rwa [←Matrix.mul_assoc,g.val_inv,Matrix.one_mul,Matrix.mul_smul] at hh
  · exact localProjectiveRightRel_quotient v g h

local instance localQuarticCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

theorem localQuarticU_integral_iff (u : LocalQuarticPGL v) (hu : u ∈ localQuarticU v)
    (f : BinaryQuartic (LocalField v)) :
    (u • f).IsLocalIntegral v ↔ f.IsLocalIntegral v := by
  obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective u.unop
  have hgu : op (ProjGenLinGroup.mk g)=u := unop_injective hg
  rw [←hgu] at hu ⊢
  rw [quarticProjective_smul_mk]
  obtain ⟨z,hz,w,hw,he⟩ := (localProjectiveRightRel_one_iff v _).mp ((localQuarticU_mem_mk v g).mp hu)
  have hgw : g.val=(z • (1:Matrix (Fin 2) (Fin 2) (LocalField v)))*w := by
    rw [Matrix.smul_mul,Matrix.one_mul,he]
  rw [hgw,←BinaryQuartic.transform_mul,BinaryQuartic.transform_scalar f z hz]
  exact f.transform_localGL2_integral_iff v w hw

end SelmerRank
