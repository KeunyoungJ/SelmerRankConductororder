import SelmerRank.ProjectiveAdjoint
import SelmerRank.SemilinearFixedBasis

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F]

def traceZeroMatrix (x : Fin 3→F) : Matrix (Fin 2) (Fin 2) F :=
  !![x 0,x 1;x 2,-x 0]

def traceZeroCoords (X : Matrix (Fin 2) (Fin 2) F) : Fin 3→F :=
  ![X 0 0,X 0 1,X 1 0]

theorem traceZeroMatrix_trace (x : Fin 3→F) : (traceZeroMatrix x).trace=0 := by
  simp [traceZeroMatrix,Matrix.trace,Fin.sum_univ_two]

theorem traceZeroCoords_matrix (x : Fin 3→F) :
    traceZeroCoords (traceZeroMatrix x)=x := by
  funext i
  fin_cases i <;> rfl

theorem traceZeroMatrix_coords (X : Matrix (Fin 2) (Fin 2) F) (h : X.trace=0) :
    traceZeroMatrix (traceZeroCoords X)=X := by
  have he : X 1 1= -X 0 0 := by
    simp [Matrix.trace,Fin.sum_univ_two] at h
    exact eq_neg_of_add_eq_zero_right h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceZeroMatrix,traceZeroCoords,he]

def adjoint3 (g : PGL(Fin 2,F)) (x : Fin 3→F) : Fin 3→F :=
  traceZeroCoords (projectiveAdjoint g (traceZeroMatrix x))

theorem adjoint3_matrix (g : PGL(Fin 2,F)) (x : Fin 3→F) :
    traceZeroMatrix (adjoint3 g x) = projectiveAdjoint g (traceZeroMatrix x) :=
  traceZeroMatrix_coords _ (by rw [projectiveAdjoint_trace,traceZeroMatrix_trace])

theorem adjoint3_mul (g h : PGL(Fin 2,F)) (x : Fin 3→F) :
    adjoint3 (g*h) x = adjoint3 g (adjoint3 h x) := by
  unfold adjoint3
  rw [projectiveAdjoint_mul]
  congr 1
  rw [traceZeroMatrix_coords _ (by rw [projectiveAdjoint_trace,traceZeroMatrix_trace])]

theorem adjoint3_one (x : Fin 3→F) : adjoint3 (1:PGL(Fin 2,F)) x=x := by
  rw [adjoint3,projectiveAdjoint_one,traceZeroCoords_matrix]

theorem traceZeroMatrix_add (x y : Fin 3→F) :
    traceZeroMatrix (x+y)=traceZeroMatrix x+traceZeroMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceZeroMatrix,Matrix.add_apply,add_comm]

theorem traceZeroMatrix_smul (a : F) (x : Fin 3→F) :
    traceZeroMatrix (a • x)=a • traceZeroMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceZeroMatrix,Matrix.smul_apply,smul_eq_mul]

theorem adjoint3_add (g : PGL(Fin 2,F)) (x y : Fin 3→F) :
    adjoint3 g (x+y)=adjoint3 g x+adjoint3 g y := by
  rw [adjoint3,traceZeroMatrix_add,projectiveAdjoint_add]
  funext i
  fin_cases i <;> rfl

theorem adjoint3_smul (g : PGL(Fin 2,F)) (a : F) (x : Fin 3→F) :
    adjoint3 g (a • x)=a • adjoint3 g x := by
  rw [adjoint3,traceZeroMatrix_smul,projectiveAdjoint_smul]
  funext i
  fin_cases i <;> rfl

def adjoint3Linear (g : PGL(Fin 2,F)) : (Fin 3→F) →ₗ[F] (Fin 3→F) where
  toFun := adjoint3 g
  map_add' := adjoint3_add g
  map_smul' := adjoint3_smul g

theorem adjoint3_injective (g : PGL(Fin 2,F)) : Function.Injective (adjoint3 g) := by
  intro x y h
  have he := congrArg (adjoint3 g⁻¹) h
  rw [←adjoint3_mul,←adjoint3_mul,inv_mul_cancel,adjoint3_one,adjoint3_one] at he
  exact he

theorem traceZeroMatrix_map {E : Type} [Field E] (φ : F→+*E) (x : Fin 3→F) :
    (traceZeroMatrix x).map φ=traceZeroMatrix (fun j=>φ (x j)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceZeroMatrix]

theorem adjoint3_map {E : Type} [Field E] (φ : F→+*E) (g : PGL(Fin 2,F)) (x : Fin 3→F) :
    (fun j=>φ (adjoint3 g x j))=adjoint3 (ProjGenLinGroup.map φ g) (fun j=>φ (x j)) := by
  have h := projectiveAdjoint_map φ g (traceZeroMatrix x)
  rw [traceZeroMatrix_map] at h
  funext j
  fin_cases j
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) E=>M 0 0) h
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) E=>M 0 1) h
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) E=>M 1 0) h

def traceZeroQ (x : Fin 3→F) : F := x 0^2+x 1*x 2

theorem traceZeroQ_det (x : Fin 3→F) : (traceZeroMatrix x).det= -traceZeroQ x := by
  rw [traceZeroMatrix,Matrix.det_fin_two_of]
  unfold traceZeroQ
  ring

theorem adjoint3_Q (g : PGL(Fin 2,F)) (x : Fin 3→F) : traceZeroQ (adjoint3 g x)=traceZeroQ x := by
  have h := projectiveAdjoint_det g (traceZeroMatrix x)
  rw [←adjoint3_matrix,traceZeroQ_det,traceZeroQ_det,neg_inj] at h
  exact h

def traceZeroPolar (x y : Fin 3→F) : F := 2*x 0*y 0+x 1*y 2+x 2*y 1

theorem traceZeroPolar_eq (x y : Fin 3→F) :
    traceZeroPolar x y=traceZeroQ (x+y)-traceZeroQ x-traceZeroQ y := by
  simp [traceZeroPolar,traceZeroQ]
  ring

theorem adjoint3_polar (g : PGL(Fin 2,F)) (x y : Fin 3→F) :
    traceZeroPolar (adjoint3 g x) (adjoint3 g y)=traceZeroPolar x y := by
  rw [traceZeroPolar_eq,←adjoint3_add,adjoint3_Q,adjoint3_Q,adjoint3_Q,traceZeroPolar_eq]

end SelmerRank
