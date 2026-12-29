import SelmerRank.ProjectiveSubspaceZero
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F]

abbrev ProjectiveLinePoint (F : Type) [Field F] := Projectivization F (Fin 2 → F)

def projectiveInfinity (F : Type) [Field F] : ProjectiveLinePoint F :=
  Projectivization.mk F (![1,0]:Fin 2→F) (fun e=>one_ne_zero (congrFun e 0))

def projectiveAffine (x : F) : ProjectiveLinePoint F :=
  Projectivization.mk F (![x,1]:Fin 2→F) (fun e=>one_ne_zero (congrFun e 1))

theorem projectiveAffine_injective : Function.Injective (projectiveAffine (F:=F)) := by
  intro x y he
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp he
  have h1 := congrFun ha 1
  have h0 := congrFun ha 0
  change a*1=1 at h1
  change a*y=x at h0
  rw [mul_one] at h1
  rw [h1,one_mul] at h0
  exact h0.symm

theorem projectiveInfinity_ne_affine (x : F) : projectiveInfinity F≠projectiveAffine x := by
  intro h
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
  have he := congrFun ha 1
  change (a:F)*1=0 at he
  simp at he

theorem projectivePoint_eq_infinity_or_affine (p : ProjectiveLinePoint F) :
    p=projectiveInfinity F ∨ ∃ x, p=projectiveAffine x := by
  let v := p.rep
  have hv := p.rep_nonzero
  by_cases hy : v 1=0
  · have hx : v 0≠0 := by
      intro h
      apply hv
      funext i
      fin_cases i <;> assumption
    apply Or.inl
    rw [← p.mk_rep,projectiveInfinity,Projectivization.mk_eq_mk_iff']
    refine ⟨v 0,?_⟩
    funext i
    fin_cases i
    · change v 0*1=v 0
      simp
    · change v 0*0=v 1
      rw [mul_zero,hy]
  · apply Or.inr
    refine ⟨v 0/v 1,?_⟩
    rw [← p.mk_rep,projectiveAffine,Projectivization.mk_eq_mk_iff']
    refine ⟨v 1,?_⟩
    funext i
    fin_cases i
    · change v 1*(v 0/v 1)=v 0
      exact mul_div_cancel₀ _ hy
    · change v 1*1=v 1
      simp

def projectiveLineOptionEquiv (F : Type) [Field F] : Option F ≃ ProjectiveLinePoint F :=
  Equiv.ofBijective (fun x=>match x with | none=>projectiveInfinity F | some x=>projectiveAffine x)
    ⟨by
      intro a b h
      cases a <;> cases b
      · rfl
      · exact (projectiveInfinity_ne_affine _ h).elim
      · exact (projectiveInfinity_ne_affine _ h.symm).elim
      · exact congrArg some (projectiveAffine_injective h),
      by intro p; rcases projectivePoint_eq_infinity_or_affine p with h|⟨x,h⟩
         exact ⟨none,h.symm⟩
         exact ⟨some x,h.symm⟩⟩

/-- The projectivity induced by an invertible two-by-two matrix. -/
def projectiveLineGLMap (g : GL (Fin 2) F) : ProjectiveLinePoint F → ProjectiveLinePoint F :=
  Projectivization.map g.val.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero g.det_ne_zero)

theorem projectiveLineGLMap_mk (g : GL (Fin 2) F) (v : Fin 2→F) (hv : v≠0) :
    projectiveLineGLMap g (Projectivization.mk F v hv)=
      Projectivization.mk F (g.val*ᵥv)
        (fun h=>hv (Matrix.mulVec_injective_of_det_ne_zero g.det_ne_zero
          (h.trans (Matrix.mulVec_zero _).symm))) := rfl

theorem projectiveLineGLMap_mul (g h : GL (Fin 2) F) (p : ProjectiveLinePoint F) :
    projectiveLineGLMap (g*h) p=projectiveLineGLMap g (projectiveLineGLMap h p) := by
  rw [← p.mk_rep,projectiveLineGLMap_mk,projectiveLineGLMap_mk,projectiveLineGLMap_mk]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
  refine ⟨1,?_⟩
  rw [one_smul,Matrix.mulVec_mulVec]
  rfl

theorem projectiveLineGLMap_one (p : ProjectiveLinePoint F) :
    projectiveLineGLMap (1 : GL (Fin 2) F) p=p := by
  rw [← p.mk_rep,projectiveLineGLMap_mk]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
  exact ⟨1,by rw [one_smul]; exact (Matrix.one_mulVec _).symm⟩

def projectiveLineGLEquiv (g : GL (Fin 2) F) : ProjectiveLinePoint F ≃ ProjectiveLinePoint F where
  toFun := projectiveLineGLMap g
  invFun := projectiveLineGLMap g⁻¹
  left_inv p := by rw [← projectiveLineGLMap_mul,inv_mul_cancel,projectiveLineGLMap_one]
  right_inv p := by rw [← projectiveLineGLMap_mul,mul_inv_cancel,projectiveLineGLMap_one]

end SelmerRank
