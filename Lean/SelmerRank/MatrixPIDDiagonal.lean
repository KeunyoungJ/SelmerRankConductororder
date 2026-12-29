import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Module
open scoped Classical BigOperators

namespace SelmerRank

/-- Smith decomposition, in the matrix coordinate system used by the
representations. The diagonal entries need no divisibility ordering. -/
theorem matrix_PID_diagonal {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (hM : M.det≠0) :
    ∃ U V : Matrix (Fin n) (Fin n) R, IsUnit U.det ∧ IsUnit V.det ∧
      ∃ a : Fin n→R,(∀ i,a i≠0) ∧ M=U*Matrix.diagonal a*V := by
  let f : (Fin n→R)→ₗ[R](Fin n→R) := M.mulVecLin
  have hf : Function.Injective f := M.mulVec_injective_of_det_ne_zero hM
  let N := LinearMap.range f
  let b := Pi.basisFun R (Fin n)
  have hN : Module.finrank R N=Module.finrank R (Fin n→R) :=
    LinearMap.finrank_range_of_inj hf
  obtain ⟨bM,a,bN,ha⟩ := N.exists_smith_normal_form_of_rank_eq b hN
  let g := LinearEquiv.ofInjective f hf
  let bD := bN.map g.symm
  let U := b.toMatrix bM
  let V := bD.toMatrix b
  let W := b.toMatrix bD
  have hU : IsUnit U.det := by
    have h := congrArg Matrix.det (Basis.toMatrix_mul_toMatrix_flip b bM)
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨_,h⟩
  have hV : IsUnit V.det := by
    have h := congrArg Matrix.det (Basis.toMatrix_mul_toMatrix_flip bD b)
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨_,h⟩
  have hWV : W*V=1 := Basis.toMatrix_mul_toMatrix_flip b bD
  have hMW : M*W=U*Matrix.diagonal a := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    change ∑ k,M i k*W k j=U i j*a j
    have h := congrFun (ha j) i
    have hh : f (bD j)=(bN j : Fin n→R) := by
      change f (g.symm (bN j))=_
      exact congrArg Subtype.val (g.apply_symm_apply (bN j))
    rw [← hh] at h
    simpa [f,U,W,Basis.toMatrix_apply,b,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,mul_comm] using h
  have hEq : M=U*Matrix.diagonal a*V := by rw [← hMW,Matrix.mul_assoc,hWV,Matrix.mul_one]
  have ha0 : ∀ i,a i≠0 := by
    intro i hi
    apply hM
    rw [hEq,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_eq_zero (Finset.mem_univ i) hi,
      mul_zero,zero_mul]
  exact ⟨U,V,hU,hV,a,ha0,hEq⟩

end SelmerRank
