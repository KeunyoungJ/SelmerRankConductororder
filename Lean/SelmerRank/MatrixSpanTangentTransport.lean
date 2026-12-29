import SelmerRank.HigherSectionMinor
import SelmerRank.RepresentationMatrixSpan

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {k : Type} [Field k] {m n : ℕ}

def matrixSpanTangentMatrices (A : Fin m→Matrix (Fin n) (Fin n) k)
    (X : Matrix (Fin m) (Fin m) k) (Y : Matrix (Fin n) (Fin n) k) :
    Fin m→Matrix (Fin n) (Fin n) k :=
  fun i j l=>matrixSpanTangent A X Y i j l

theorem matrixSpanTangentMatrices_eq (A : Fin m→Matrix (Fin n) (Fin n) k)
    (X : Matrix (Fin m) (Fin m) k) (Y : Matrix (Fin n) (Fin n) k) (i : Fin m) :
    matrixSpanTangentMatrices A X Y i=(∑ j,X j i • A j)+Y.transpose*A i+A i*Y := by
  ext j l
  simp [matrixSpanTangentMatrices,matrixSpanTangent,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.sum_add_distrib,add_assoc]

theorem matrixSpanTangentMatrices_symmetric (A : Fin m→Matrix (Fin n) (Fin n) k)
    (X : Matrix (Fin m) (Fin m) k) (Y : Matrix (Fin n) (Fin n) k)
    (hA : ∀ i,(A i).transpose=A i) (i : Fin m) :
    (matrixSpanTangentMatrices A X Y i).transpose=matrixSpanTangentMatrices A X Y i := by
  rw [matrixSpanTangentMatrices_eq]
  simp only [transpose_add,transpose_sum,transpose_smul,hA,transpose_mul,transpose_transpose]
  abel

/-- The tangent under a span/congruence change of coordinates is the
transformation of the conjugated tangent directions. -/
theorem matrixSpanTangent_transport (A : Fin m→Matrix (Fin n) (Fin n) k)
    (g X X' : Matrix (Fin m) (Fin m) k) (h Y Y' : Matrix (Fin n) (Fin n) k)
    (hg : g*X=X'*g) (hh : h*Y=Y'*h) (i : Fin m) :
    matrixSpanTangentMatrices (matrixSpanTransform A g h) X Y i =
      matrixSpanTransform (matrixSpanTangentMatrices A X' Y') g h i := by
  rw [matrixSpanTangentMatrices_eq]
  let B := matrixSpanTransform A g h
  let C := ∑ j,g j i • A j
  have hs : (∑ j,X j i • B j)=h.transpose*(∑ j,(g*X) j i • A j)*h := by
    have he := congrFun (matrixSpanTransform_mul A g X h 1) i
    simpa only [B,matrixSpanTransform,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one] using he
  have hspan : (∑ j,(X'*g) j i • A j)=∑ j,g j i • (∑ l,X' l j • A l) := by
    simp only [Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_comm]
  have htr : Y.transpose*h.transpose=h.transpose*Y'.transpose := by
    rw [←transpose_mul,hh,transpose_mul]
  change (∑ j,X j i • B j)+Y.transpose*B i+B i*Y=_
  rw [hs,hg,hspan]
  change h.transpose*(∑ j,g j i • (∑ l,X' l j • A l))*h+
    Y.transpose*(h.transpose*C*h)+(h.transpose*C*h)*Y=
    h.transpose*(∑ j,g j i • matrixSpanTangentMatrices A X' Y' j)*h
  simp_rw [matrixSpanTangentMatrices_eq]
  simp only [smul_add,Finset.sum_add_distrib,Matrix.mul_add,Matrix.add_mul]
  congr 1
  · congr 1
    rw [show (∑ j,g j i • (Y'.transpose*A j))=Y'.transpose*C from by
      unfold C
      simp only [Matrix.mul_sum,Matrix.mul_smul]]
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,htr]
    simp only [Matrix.mul_assoc]
  · rw [show (∑ j,g j i • (A j*Y'))=C*Y' from by
      unfold C
      simp only [Matrix.sum_mul,Matrix.smul_mul]]
    simp only [Matrix.mul_assoc,hh]

end SelmerRank
