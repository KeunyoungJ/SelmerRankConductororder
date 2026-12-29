import SelmerRank.QuarticLocalComparison

/-! The determinant-preserving adjoint action of PGL on trace-zero
two-by-two matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F]
local notation "G" => PGL(Fin 2,F)
local notation "M" => Matrix (Fin 2) (Fin 2) F

def glAdjoint (g : GL (Fin 2) F) (X : M) : M :=
  g.val * X * (g⁻¹).val

theorem glAdjoint_scalar (u : Fˣ) (X : M) :
    glAdjoint (GeneralLinearGroup.scalar (Fin 2) u) X=X := by
  have hs (v : Fˣ) : (GeneralLinearGroup.scalar (Fin 2) v).val=(v:F) • (1:M) := by
    ext i j
    simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  rw [glAdjoint,←map_inv,hs,hs,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    smul_smul,Units.inv_mul,one_smul]

theorem glAdjoint_mul (g h : GL (Fin 2) F) (X : M) :
    glAdjoint (g*h) X=glAdjoint g (glAdjoint h X) := by
  simp only [glAdjoint,_root_.mul_inv_rev,Units.val_mul]
  noncomm_ring

def projectiveAdjoint (g : G) (X : M) : M :=
  glAdjoint (quarticProjectiveRepresentative g) X

theorem projectiveAdjoint_mk (g : GL (Fin 2) F) (X : M) :
    projectiveAdjoint (ProjGenLinGroup.mk g) X=glAdjoint g X := by
  let h := quarticProjectiveRepresentative (ProjGenLinGroup.mk g)
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (quarticProjectiveRepresentative_spec (ProjGenLinGroup.mk g))
  change glAdjoint h X=glAdjoint g X
  rw [←hu,glAdjoint_mul,glAdjoint_scalar]

theorem projectiveAdjoint_mul (g h : G) (X : M) :
    projectiveAdjoint (g*h) X=projectiveAdjoint g (projectiveAdjoint h X) := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  obtain ⟨h,rfl⟩ := ProjGenLinGroup.mk_surjective h
  rw [←map_mul,projectiveAdjoint_mk,projectiveAdjoint_mk,projectiveAdjoint_mk,glAdjoint_mul]

theorem projectiveAdjoint_one (X : M) : projectiveAdjoint (1:G) X=X := by
  rw [←map_one (ProjGenLinGroup.mk (n:=Fin 2) (R:=F)),projectiveAdjoint_mk]
  simp [glAdjoint]

theorem projectiveAdjoint_add (g : G) (X Y : M) :
    projectiveAdjoint g (X+Y)=projectiveAdjoint g X+projectiveAdjoint g Y := by
  simp [projectiveAdjoint,glAdjoint,mul_add,add_mul]

theorem projectiveAdjoint_smul (g : G) (a : F) (X : M) :
    projectiveAdjoint g (a • X)=a • projectiveAdjoint g X := by
  simp [projectiveAdjoint,glAdjoint]

theorem projectiveAdjoint_trace (g : G) (X : M) : (projectiveAdjoint g X).trace=X.trace :=
  Matrix.trace_units_conj _ _

theorem projectiveAdjoint_det (g : G) (X : M) : (projectiveAdjoint g X).det=X.det :=
  Matrix.det_units_conj _ _

theorem projectiveAdjoint_map {E : Type} [Field E] (φ : F →+* E)
    (g : G) (X : M) :
    (projectiveAdjoint g X).map φ = projectiveAdjoint (ProjGenLinGroup.map φ g) (X.map φ) := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [projectiveAdjoint_mk,ProjGenLinGroup.map_mk,projectiveAdjoint_mk]
  simp [glAdjoint,Matrix.map_mul,←map_inv]

theorem projectiveAdjoint_injective (g : G) : Function.Injective (projectiveAdjoint g) := by
  intro X Y h
  have he := congrArg (projectiveAdjoint g⁻¹) h
  rw [←projectiveAdjoint_mul,←projectiveAdjoint_mul,inv_mul_cancel,projectiveAdjoint_one,projectiveAdjoint_one] at he
  exact he


theorem projectiveLinear_map_injective {E : Type} [Field E] (φ : F →+* E) :
    Function.Injective (ProjGenLinGroup.map (n:=Fin 2) φ) := by
  intro q q' he
  obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective q
  obtain ⟨B,rfl⟩ := ProjGenLinGroup.mk_surjective q'
  rw [ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk] at he
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  obtain ⟨i,j,hij⟩ := generalLinear_exists_nonzero_entry A
  let t := B i j/A i j
  have hentry := congrArg (fun g : GL (Fin 2) E => g i j) hu
  rw [generalLinear_right_scalar_entry,GeneralLinearGroup.map_apply,GeneralLinearGroup.map_apply] at hentry
  have ht : φ t=(u:E) := by
    dsimp [t]
    rw [map_div₀]
    exact (div_eq_iff ((map_ne_zero φ).mpr hij)).mpr hentry.symm
  have ht₀ : t≠0 := fun h => u.ne_zero (ht.symm.trans (by rw [h,map_zero]))
  let t₀ := Units.mk0 t ht₀
  have htu : Units.map φ t₀=u := Units.ext ht
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨t₀,generalLinear_map_injective φ ?_⟩
  rw [map_mul,GeneralLinearGroup.map_scalar,htu,hu]

end SelmerRank
