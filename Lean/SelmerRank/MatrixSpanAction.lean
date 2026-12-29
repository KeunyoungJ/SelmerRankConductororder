import SelmerRank.AlternatingAction
import SelmerRank.QuadricResolvent

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F] {m n : ℕ}

/-- Right action on a span of bilinear forms, using the transpose of
the left linear-combination matrix. Both factors thus have ordinary
matrix multiplication as their right-action convention. -/
def matrixSpanTransform (A : Fin m→Matrix (Fin n) (Fin n) F)
    (g : Matrix (Fin m) (Fin m) F) (h : Matrix (Fin n) (Fin n) F) :
    Fin m→Matrix (Fin n) (Fin n) F :=
  fun i=>h.transpose*(∑ j,g j i • A j)*h

theorem matrixSpanTransform_one (A : Fin m→Matrix (Fin n) (Fin n) F) :
    matrixSpanTransform A 1 1=A := by
  funext i
  unfold matrixSpanTransform
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem matrixSpanTransform_mul (A : Fin m→Matrix (Fin n) (Fin n) F)
    (g g' : Matrix (Fin m) (Fin m) F) (h h' : Matrix (Fin n) (Fin n) F) :
    matrixSpanTransform (matrixSpanTransform A g h) g' h'=
      matrixSpanTransform A (g*g') (h*h') := by
  funext i
  unfold matrixSpanTransform
  have he : (∑ j,g' j i • (h.transpose*(∑ k,g k j • A k)*h))=
      h.transpose*(∑ k,(g*g') k i • A k)*h := by
    have hlin : (∑ j,g' j i • (∑ k,g k j • A k))=∑ k,(g*g') k i • A k := by
      simp only [Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]
    simpa only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul] using congrArg (fun B=>h.transpose*B*h) hlin
  rw [he,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem matrixSpanTransform_transpose (A : Fin m→Matrix (Fin n) (Fin n) F)
    (g : Matrix (Fin m) (Fin m) F) (h : Matrix (Fin n) (Fin n) F) (s : F)
    (hA : ∀ i,(A i).transpose=s • A i) (i : Fin m) :
    (matrixSpanTransform A g h i).transpose=s • matrixSpanTransform A g h i := by
  unfold matrixSpanTransform
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_sum]
  simp only [Matrix.transpose_smul,hA]
  have he : (∑ j,g j i • (s • A j))=s • ∑ j,g j i • A j := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm]
  rw [he,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc]

theorem matrixSpanTransform_diagonal (A : Fin m→Matrix (Fin n) (Fin n) F)
    (g : Fin m→F) (h : Fin n→F) (i : Fin m) (j k : Fin n) :
    matrixSpanTransform A (Matrix.diagonal g) (Matrix.diagonal h) i j k=g i*h j*h k*A i j k := by
  unfold matrixSpanTransform
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,
      Matrix.smul_apply,smul_eq_mul]
    ring
  · intro a _ ha
    simp [ha]
  · simp

theorem matrixSpanTransform_quadric [CharZero F] (A : Fin 2→Matrix (Fin 4) (Fin 4) F)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F) :
    quadricPairTransform (A 0) (A 1) g.transpose h=
      (matrixSpanTransform A g h 0,matrixSpanTransform A g h 1) := by
  apply Prod.ext <;> simp [quadricPairTransform,matrixSpanTransform,Fin.sum_univ_two]

theorem matrixSpanTransform_pfaffian (A : AlternatingFive F)
    (g h : Matrix (Fin 5) (Fin 5) F) :
    (A.transform h g.transpose).val=matrixSpanTransform A.val g h := rfl

end SelmerRank
