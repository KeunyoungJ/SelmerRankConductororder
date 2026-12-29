import SelmerRank.MatrixSpanAction
import SelmerRank.RepresentationMatrixSpan
import SelmerRank.LocalConstrainedPairCoset

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix
open scoped Classical BigOperators NumberField

namespace SelmerRank
variable {F : Type} [Field F] {m n : ℕ}

/-- The central torus acts trivially on the actual tensor model. -/
theorem matrixSpanTransform_central (A : Fin m→Matrix (Fin n) (Fin n) F)
    (g : Matrix (Fin m) (Fin m) F) (h : Matrix (Fin n) (Fin n) F) (t : F) (ht : t≠0) :
    matrixSpanTransform A (t⁻¹^2 • g) (t • h)=matrixSpanTransform A g h := by
  funext i
  unfold matrixSpanTransform
  simp only [Matrix.transpose_smul,Matrix.smul_apply,smul_eq_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have he : (∑ x,(t⁻¹^2*g x i) • A x)=t⁻¹^2 • ∑ x,g x i • A x := by
    rw [Finset.smul_sum]
    simp only [smul_smul]
  rw [he,Matrix.mul_smul,Matrix.smul_mul,smul_smul,show (t*t)*t⁻¹^2=1 by field_simp,one_smul]

theorem quadricVectorTransform_central (a : Fin 20→F)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F) (t : F) (ht : t≠0) :
    quadricVectorTransform a (t⁻¹^2 • g) (t • h)=quadricVectorTransform a g h := by
  unfold quadricVectorTransform
  rw [matrixSpanTransform_central _ _ _ _ ht]

theorem pfaffianVectorTransform_central (a : Fin 50→F)
    (g h : Matrix (Fin 5) (Fin 5) F) (t : F) (ht : t≠0) :
    pfaffianVectorTransform a (t⁻¹^2 • g) (t • h)=pfaffianVectorTransform a g h := by
  unfold pfaffianVectorTransform
  rw [matrixSpanTransform_central _ _ _ _ ht]

end SelmerRank
