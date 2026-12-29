import SelmerRank.HigherLowResolvent
import SelmerRank.QuadricSectionValues
import SelmerRank.QuarticTrivialStabilizer
import SelmerRank.QuarticLatticeDenominators

/-! The projective pencil is the first factor of the central quotient.
A change of genus-one model acts on the roots by this projectivity. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix MulOpposite
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup HigherRecord HigherWeilNormalized
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [Field F]

def pencilKernel : Kernel F →* PGL(Fin 2,F) :=
  ProjGenLinGroup.mk.comp ((MonoidHom.fst _ _).comp (character (F:=F)).ker.subtype)

def pencilMap : GroupFour F →* PGL(Fin 2,F) :=
  QuotientGroup.lift central.range pencilKernel (by
    rintro _ ⟨u,rfl⟩
    change ProjGenLinGroup.mk (GeneralLinearGroup.scalar (Fin 2) (u ^ (-2:ℤ))) = 1
    exact ProjGenLinGroup.mk_scalar _)

theorem pencil_project (x : Kernel F) : pencilMap (project x) = ProjGenLinGroup.mk x.val.1 := rfl

theorem pencil_change [CharZero F] (x : Fin 20 → F)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F) (hg : g.det*h.det = 1) :
    resolvent (quadricVectorTransform x g h) = (resolvent x).transform g := by
  have he : quadricCoordinates (quadricVectorTransform x g h) =
      quadricPairTransform (quadricCoordinates x).1 (quadricCoordinates x).2 g.transpose h := by
    change (quadricTensor (quadricVectorTransform x g h) 0,quadricTensor (quadricVectorTransform x g h) 1)=
      quadricPairTransform (quadricTensor x 0) (quadricTensor x 1) g.transpose h
    rw [matrixSpanTransform_quadric (quadricTensor x) g h,quadricVectorTransform_tensor]
  unfold HigherRecord.resolvent
  rw [he,quadricPairTransform_resolvent _ _ _ _ (by rw [det_transpose]; exact hg),transpose_transpose]

theorem pencil_act [CharZero F] (g : GroupFour F) (x : Fin 20 → F) :
    (resolvent (g • x)).projectiveTransform (pencilMap g) = resolvent x := by
  obtain ⟨a,rfl⟩ := project_surjective g
  have hd : a.val.1.val.det*a.val.2.val.det = 1 := by
    have h := (WeilPairAction.four F).character a
    rw [pow_one] at h
    exact h
  rw [pencil_project,BinaryQuartic.projectiveTransform_mk]
  have e := pencil_change (project a • x) _ _ hd
  rw [←QuadricAdelicAction.smul_project,inv_smul_smul] at e
  exact e.symm

theorem pencil_section [CharZero F] (z : Fin 2 → F) :
    resolvent (sectionFour z) = (trivialQuartic (z 0) (z 1)).scaleCoeffs 16 := by
  rw [HigherRecord.resolvent,sectionFour,quadricSection_resolvent]
  simp [BinaryQuartic.scaleCoeffs,trivialQuartic]
  constructor <;> ring_nf
  simp


theorem pencil_fixes [CharZero F] (z : Fin 2 → F) (g : GroupFour F)
    (h : g • sectionFour z = sectionFour z) :
    (trivialQuartic (z 0) (z 1)).projectiveTransform (pencilMap g) = trivialQuartic (z 0) (z 1) := by
  have he := pencil_act g (sectionFour z)
  rw [h,pencil_section] at he
  unfold BinaryQuartic.projectiveTransform at he ⊢
  rw [BinaryQuartic.scaleCoeffs_transform] at he
  have hc := congrArg (fun f => f.scaleCoeffs ((16:F)⁻¹)) he
  rw [BinaryQuartic.scaleCoeffs_mul,BinaryQuartic.scaleCoeffs_mul,
    inv_mul_cancel₀ (by norm_num : (16:F) ≠ 0),BinaryQuartic.scaleCoeffs_one,
    BinaryQuartic.scaleCoeffs_one] at hc
  exact hc

theorem pencil_square [CharZero F] (z : Fin 2 → F)
    (hz : (trivialQuartic (z 0) (z 1)).nonsingular)
    (g : GroupFour F) (h : g • sectionFour z = sectionFour z) :
    pencilMap g * pencilMap g = 1 := by
  let s : MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (trivialQuartic (z 0) (z 1)) :=
    ⟨op (pencilMap g),pencil_fixes z g h⟩
  have he := trivialQuarticStabilizer_sq_one _ _ hz s
  exact congrArg (fun t => t.val.unop) he

def pencil_roots [CharZero F] (z : Fin 2 → F) (g : GroupFour F) :
    (trivialQuartic (z 0) (z 1)).projectiveRoots ≃ (resolvent (g • sectionFour z)).projectiveRoots := by
  let A := resolvent (g • sectionFour z)
  let M := quarticProjectiveRepresentative (pencilMap g)
  have e : A.transform M.val = (trivialQuartic (z 0) (z 1)).scaleCoeffs 16 :=
    (pencil_act g (sectionFour z)).trans (pencil_section z)
  refine (projectiveLineGLEquiv M).subtypeEquiv (fun p => ?_)
  rw [←BinaryQuartic.projectiveRoots_scaleCoeffs _ 16 (by norm_num),←e]
  exact A.mem_projectiveRoots_transform M p


theorem pencil_roots_value [CharZero F] (z : Fin 2 → F) (g : GroupFour F)
    (p : (trivialQuartic (z 0) (z 1)).projectiveRoots) :
    (pencil_roots z g p).val = projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap g)) p.val := rfl

theorem pencil_value_mul (g h : GroupFour F) (p : ProjectiveLinePoint F) :
    projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap (g*h))) p =
      projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap g))
        (projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap h)) p) := by
  rw [←projectiveLineGLMap_mul]
  exact projectiveLineGLMap_eq_of_mk _ _ (by rw [quarticProjectiveRepresentative_spec,map_mul,map_mul,
    quarticProjectiveRepresentative_spec,quarticProjectiveRepresentative_spec]) p

end SelmerRank.HigherSiegel
