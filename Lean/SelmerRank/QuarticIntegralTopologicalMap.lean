import SelmerRank.QuarticProjectiveTopology

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def localQuarticIntegralMap (g : GL (Fin 2) (LocalIntegers v)) : LocalQuarticPGL v :=
  op (ProjGenLinGroup.mk (GeneralLinearGroup.map (LocalIntegers v).subtype g))

theorem localQuarticIntegralMap_range :
    Set.range (localQuarticIntegralMap v)=(localQuarticU v : Set (LocalQuarticPGL v)) := by
  ext l
  constructor
  · rintro ⟨g,rfl⟩
    unfold localQuarticIntegralMap
    rw [SetLike.mem_coe,localQuarticU_mem_mk,localProjectiveRightRel_one_iff]
    refine ⟨1,one_ne_zero,(GeneralLinearGroup.map (LocalIntegers v).subtype g).val,?_,by rw [one_smul]⟩
    exact localGL_of_integral v g.val g.det.isUnit
  · intro hl
    obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective l.unop
    have hgl : op (ProjGenLinGroup.mk g)=l := unop_injective hg
    have h := (localQuarticU_mem_mk v g).mp (hgl.symm ▸ hl)
    obtain ⟨z,hz,w,hw,he⟩ := (localProjectiveRightRel_one_iff v _).mp h
    let W := GeneralLinearGroup.mk'' (localGL_lift v w hw) (localGL_lift_det_unit v w hw)
    let a := GeneralLinearGroup.map (LocalIntegers v).subtype W
    have ha : a.val=w := localGL_lift_map v w hw
    have hp := QuarticPoint.projective_mk_eq_of_smul (g:=g) (h:=a) hz (he.trans (congrArg (z • ·) ha).symm)
    refine ⟨W,?_⟩
    change op (ProjGenLinGroup.mk a)=l
    rw [←hp,hgl]


end SelmerRank
