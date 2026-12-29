import SelmerRank.CubicFiniteAdeles
import SelmerRank.CubicArchAction
import SelmerRank.CubicPointArrival
import SelmerRank.QuarticLocalAdmissible

set_option autoImplicit false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

instance ternaryCubicProjectiveAction {F : Type} [Field F] :
    MulAction (PGL(Fin 3,F))ᵐᵒᵖ (TernaryCubic F) where
  smul := CubicSiegel.act
  one_smul f := by
    change CubicSiegel.act 1 f = f
    rw [show (1 : (PGL(Fin 3,F))ᵐᵒᵖ) = op (ProjGenLinGroup.mk 1) by simp,
      CubicSiegel.act_mk,Units.val_one,TernaryCubic.transform_one]
  mul_smul := CubicSiegel.act_mul

theorem cubicProjective_smul_mk {F : Type} [Field F] (G : GL (Fin 3) F) (f : TernaryCubic F) :
    (op (ProjGenLinGroup.mk G)) • f = f.transform G.val := CubicSiegel.act_mk G f

theorem localCubicU_rel_one (G : GL (Fin 3) (LocalField v)) :
    op (ProjGenLinGroup.mk G) ∈ localCubicU v ↔ localProjectiveMatrixRel v 1 G.val := by
  have hscalar (z : (LocalField v)ˣ) : (GeneralLinearGroup.scalar (Fin 3) z).val =
      (z : LocalField v) • (1 : Matrix (Fin 3) (Fin 3) (LocalField v)) := by
    ext i j
    simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  rw [← SetLike.mem_coe,← localCubicU_image]
  constructor
  · rintro ⟨W,hW,he⟩
    obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (op_injective he)
    refine ⟨u.val,u.ne_zero,W.val,hW,?_⟩
    rw [← hu,Units.val_mul,hscalar,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
  · rintro ⟨z,hz,w,hw,he⟩
    let W := GeneralLinearGroup.mkOfDetNeZero w (localGL_det_ne_zero v hw)
    refine ⟨W,hw,?_⟩
    apply congrArg op
    apply ProjGenLinGroup.mk_eq_mk_iff.mpr
    refine ⟨Units.mk0 z hz,Units.ext ?_⟩
    rw [Units.val_mul,hscalar,Matrix.mul_smul,Matrix.mul_one]
    change z • w = G.val
    simpa only [Matrix.one_mul] using he.symm

theorem localCubicU_rightRel (G H : GL (Fin 3) (LocalField v)) :
    QuotientGroup.rightRel (localCubicU v) (op (ProjGenLinGroup.mk G))
      (op (ProjGenLinGroup.mk H)) ↔ localProjectiveMatrixRel v G.val H.val := by
  rw [QuotientGroup.rightRel_apply,
    show op (ProjGenLinGroup.mk H) * (op (ProjGenLinGroup.mk G))⁻¹ =
      op (ProjGenLinGroup.mk (G⁻¹*H)) by rw [map_mul,map_inv,op_mul,op_inv],
    localCubicU_rel_one]
  constructor
  · rintro ⟨z,hz,w,hw,he⟩
    refine ⟨z,hz,w,hw,?_⟩
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) (LocalField v) => G.val*M) he
    change G.val*(G.inv*H.val) = G.val*(z • (1*w)) at h
    rwa [← Matrix.mul_assoc,G.val_inv,Matrix.one_mul,Matrix.one_mul,Matrix.mul_smul] at h
  · rintro ⟨z,hz,w,hw,he⟩
    refine ⟨z,hz,w,hw,?_⟩
    change G.inv*H.val = _
    rw [he,Matrix.mul_smul,← Matrix.mul_assoc,G.inv_val]

theorem localCubicU_integral_iff (g : LocalCubicPGL v) (hg : g ∈ localCubicU v)
    (f : TernaryCubic (LocalField v)) : (g • f).IsLocalIntegral v ↔ f.IsLocalIntegral v := by
  rw [← SetLike.mem_coe,← localCubicU_image] at hg
  obtain ⟨G,hG,rfl⟩ := hg
  rw [cubicProjective_smul_mk]
  exact f.transform_localGL_integral_iff v G.val hG

end SelmerRank
