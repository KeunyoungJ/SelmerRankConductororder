import SelmerRank.CubicPointCoordinates

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

def cubicSplitLinear (a : Fin 10 → F) : Prop :=
  ∃ M : Matrix (Fin 3) (Fin 3) F, ternaryCubicOfCoeffs a =
    matrixLinearForms M 0 * matrixLinearForms M 1 * matrixLinearForms M 2

theorem pderiv_matrixLinearForms_three (M : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    pderiv i (matrixLinearForms M j) = C (M j i) := by
  fin_cases i <;> simp [matrixLinearForms,Fin.sum_univ_three]

def cubicSplitHessianMatrix (u : Fin 3 → F) : Matrix (Fin 3) (Fin 3) F :=
  !![0,u 2,u 1;u 2,0,u 0;u 1,u 0,0]

theorem cubicSplitHessianMatrix_det (u : Fin 3 → F) :
    (cubicSplitHessianMatrix u).det = 2*(u 0*u 1*u 2) := by
  simp [cubicSplitHessianMatrix,Matrix.det_fin_three]
  ring

theorem cubicSplitHessian_matrix (a : Fin 10 → F) (M : Matrix (Fin 3) (Fin 3) F)
    (h : ternaryCubicOfCoeffs a =
      matrixLinearForms M 0 * matrixLinearForms M 1 * matrixLinearForms M 2) (x y z : F) :
    ternaryCubicHessianMatrix a x y z =
      M.transpose * cubicSplitHessianMatrix (eval ![x,y,z] ∘ matrixLinearForms M) * M := by
  rw [ternaryCubicHessianMatrix_eq,h]
  ext i j
  simp [Matrix.mul_apply,Fin.sum_univ_three,cubicSplitHessianMatrix,pderiv_matrixLinearForms_three]
  ring

/-- A product of linear forms, including a product of dependent or
repeated lines, has Hessian determinant proportional to itself. -/
theorem cubicSplitLinear_hessian [Infinite F] (a : Fin 10 → F) (hs : cubicSplitLinear a) :
    ∃ c : F, ternaryCubicHessianCoeffs a = fun i => c * a i := by
  obtain ⟨M,h⟩ := hs
  have he : ternaryCubicOfCoeffs (ternaryCubicHessianCoeffs a) =
      C (2*M.det^2)*ternaryCubicOfCoeffs a := by
    apply MvPolynomial.funext
    intro w
    rw [show w = ![w 0,w 1,w 2] by funext i;fin_cases i <;> rfl,
      ternaryCubicHessianCoeffs_eq,cubicSplitHessian_matrix _ _ h,Matrix.det_mul,
      Matrix.det_mul,Matrix.det_transpose,cubicSplitHessianMatrix_det,h]
    simp only [Function.comp_apply,map_mul,eval_C]
    ring
  refine ⟨2*M.det^2,?_⟩
  funext i
  rw [←ternaryCubicOfCoeffs_coeff (ternaryCubicHessianCoeffs a) i,he,
    MvPolynomial.coeff_C_mul,ternaryCubicOfCoeffs_coeff]

end SelmerRank
