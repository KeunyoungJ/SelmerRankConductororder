import SelmerRank.TraceZeroAdjoint

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F]

def traceZeroPolarMatrix : Matrix (Fin 3) (Fin 3) F :=
  !![2,0,0;0,0,1;0,1,0]

theorem traceZeroPolarMatrix_det : (traceZeroPolarMatrix (F:=F)).det= -2 := by
  simp [traceZeroPolarMatrix,Matrix.det_fin_three]

theorem traceZeroPolar_matrix (x y : Fin 3→F) :
    dotProduct x (traceZeroPolarMatrix *ᵥ y)=traceZeroPolar x y := by
  simp [traceZeroPolarMatrix,traceZeroPolar,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem traceZeroPolar_self (x : Fin 3→F) : traceZeroPolar x x=2*traceZeroQ x := by
  unfold traceZeroPolar traceZeroQ
  ring

theorem traceZeroPolar_sum (B : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    (B.transpose * (traceZeroPolarMatrix (F:=F)) * B) i j = traceZeroPolar (fun a=>B a i) (fun a=>B a j) := by
  simp [traceZeroPolarMatrix,traceZeroPolar,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem traceZeroPolar_mat_map {E : Type} [Field E] (φ : F→+*E) (x y : Fin 3→F) :
    φ (traceZeroPolar x y)=traceZeroPolar (fun i=>φ (x i)) (fun i=>φ (y i)) := by
  simp [traceZeroPolar,map_ofNat]

theorem traceZeroPolarMatrix_map {E : Type} [Field E] (φ : F→+*E) :
    (traceZeroPolarMatrix (F:=F)).map φ = traceZeroPolarMatrix (F:=E) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceZeroPolarMatrix,map_ofNat]

theorem adjoint3_mulVec (g : PGL(Fin 2,F)) (B : Matrix (Fin 3) (Fin 3) F) (x : Fin 3→F) :
    adjoint3 g (B *ᵥ x) = (Matrix.of fun i j=>adjoint3 g (fun a=>B a j) i) *ᵥ x := by
  have he : B *ᵥ x = ∑ j, x j • (fun i=>B i j) := by
    funext i
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [he]
  change adjoint3Linear g (∑ j, x j • (fun i=>B i j)) = _
  rw [map_sum]
  simp_rw [map_smul]
  funext i
  simp [adjoint3Linear,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]

theorem adjoint3_matrix_det_ne_zero (g : PGL(Fin 2,F)) (B : Matrix (Fin 3) (Fin 3) F)
    (hB : B.det≠0) : (Matrix.of fun i j=>adjoint3 g (fun a=>B a j) i).det≠0 := by
  intro h
  obtain ⟨x,hx,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [←adjoint3_mulVec] at h
  have hzero : adjoint3 g 0=0 := (adjoint3Linear g).map_zero
  rw [←hzero] at h
  exact hB (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hx,adjoint3_injective g h⟩)

end SelmerRank
