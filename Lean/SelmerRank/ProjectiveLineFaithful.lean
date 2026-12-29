import SelmerRank.QuarticProjectiveRoots
import SelmerRank.ProjectiveLinearDescent

set_option autoImplicit false
noncomputable section
open Matrix Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F]

theorem projectiveLineGLMap_infty_eq (g : GL (Fin 2) F)
    (h : projectiveLineGLMap g (projectiveInfinity F)=projectiveInfinity F) :
    g 1 0=0 := by
  unfold projectiveInfinity at h
  rw [projectiveLineGLMap_mk] at h
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
  have he := congrFun ha 1
  change a*0=(g.val*ᵥ(![1,0]:Fin 2→F)) 1 at he
  simpa [Matrix.mulVec, dotProduct,Fin.sum_univ_two] using he.symm

theorem projectiveLineGLMap_affine_eq (g : GL (Fin 2) F) (x : F)
    (h : projectiveLineGLMap g (projectiveAffine x)=projectiveAffine x) :
    (g 0 0*x+g 0 1)=(g 1 0*x+g 1 1)*x := by
  unfold projectiveAffine at h
  rw [projectiveLineGLMap_mk] at h
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  change a*x=(g.val*ᵥ(![x,1]:Fin 2→F)) 0 at h0
  change a*1=(g.val*ᵥ(![x,1]:Fin 2→F)) 1 at h1
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] at h0 h1
  rw [← h0,← h1]

theorem projectiveLineGLMap_three_fixed (g : GL (Fin 2) F) (x y : F) (hxy : x≠y)
    (hi : projectiveLineGLMap g (projectiveInfinity F)=projectiveInfinity F)
    (hx : projectiveLineGLMap g (projectiveAffine x)=projectiveAffine x)
    (hy : projectiveLineGLMap g (projectiveAffine y)=projectiveAffine y) :
    ProjGenLinGroup.mk g=1 := by
  have h10 := projectiveLineGLMap_infty_eq g hi
  have h1 := projectiveLineGLMap_affine_eq g x hx
  have h2 := projectiveLineGLMap_affine_eq g y hy
  rw [h10,zero_mul,zero_add] at h1 h2
  have he : (g 0 0-g 1 1)*(x-y)=0 := by linear_combination h1-h2
  have h00 : g 0 0=g 1 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hxy))
  have h01 : g 0 1=0 := by rw [h00] at h1; linear_combination h1
  have hn : g 1 1≠0 := by
    intro hz
    apply g.det_ne_zero
    rw [Matrix.det_fin_two,h10,hz,mul_zero,mul_zero,sub_zero]
  let a := Units.mk0 (g 1 1) hn
  have hg : g=GeneralLinearGroup.scalar (Fin 2) a := by
    apply Units.ext
    ext i j
    rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [a,h00,h01,h10]
  rw [hg,mk_scalar]

variable [CharZero F] [IsAlgClosed F]

theorem projectiveLineGLMap_trivialQuartic_fixed (A B : F) (hn : (trivialQuartic A B).nonsingular)
    (g : GL (Fin 2) F) (hf : ∀ p∈(trivialQuartic A B).projectiveRoots, projectiveLineGLMap g p=p) :
    ProjGenLinGroup.mk g=1 := by
  let S := (cubicRootsPoly A B).roots.toFinset
  have hc : S.card=3 := cubicRootsPoly_card A B hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<(S.erase x).card by rw [Finset.card_erase_of_mem hx]; omega)
  exact projectiveLineGLMap_three_fixed g x y (Finset.ne_of_mem_erase hy).symm
    (hf _ ((BinaryQuartic.mem_projectiveRoots_infinity _).mpr rfl))
    (hf _ ((trivialQuartic_mem_affine A B x).mpr hx))
    (hf _ ((trivialQuartic_mem_affine A B y).mpr (Finset.mem_of_mem_erase hy)))

theorem projectiveLineGLMap_trivialQuartic_agree (A B : F) (hn : (trivialQuartic A B).nonsingular)
    (g h : GL (Fin 2) F)
    (he : ∀ p∈(trivialQuartic A B).projectiveRoots, projectiveLineGLMap g p=projectiveLineGLMap h p) :
    ProjGenLinGroup.mk g=ProjGenLinGroup.mk h := by
  have hf := projectiveLineGLMap_trivialQuartic_fixed A B hn (h⁻¹*g) (by
    intro p hp
    rw [projectiveLineGLMap_mul,he p hp,← projectiveLineGLMap_mul,inv_mul_cancel,projectiveLineGLMap_one])
  rw [map_mul,map_inv,inv_mul_eq_one] at hf
  exact hf.symm

end SelmerRank
