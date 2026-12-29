import SelmerRank.QuarticProjectiveTopology

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localQuarticU_image :
    (fun g : GL (Fin 2) (LocalField v)=>op (ProjGenLinGroup.mk g)) ''
      {g | localGL2 v g.val}=(localQuarticU v : Set (LocalQuarticPGL v)) := by
  ext l
  constructor
  · rintro ⟨g,hg,rfl⟩
    rw [SetLike.mem_coe,localQuarticU_mem_mk,localProjectiveRightRel_one_iff]
    exact ⟨1,one_ne_zero,g.val,hg,by rw [one_smul]⟩
  · intro hl
    obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective l.unop
    have hgl : op (ProjGenLinGroup.mk g)=l := unop_injective hg
    obtain ⟨z,hz,w,hw,he⟩ := (localProjectiveRightRel_one_iff v _).mp
      ((localQuarticU_mem_mk v g).mp (hgl.symm ▸ hl))
    let W := GeneralLinearGroup.mkOfDetNeZero w (localGL2_det_ne_zero v hw)
    have hp := QuarticPoint.projective_mk_eq_of_smul (g:=g) (h:=W) hz he
    exact ⟨W,hw,by change op (ProjGenLinGroup.mk W)=l; rw [←hp,hgl]⟩


end SelmerRank
