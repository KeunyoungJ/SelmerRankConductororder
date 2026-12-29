import SelmerRank.MatrixSLCharts
import SelmerRank.CubicWeierstrassTangent

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]
local notation "D" => TrivSqZeroExt R R

def dualMatrix {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) D :=
  fun i j => ⟨A i j,B i j⟩

def dualMatrixFst {m n : ℕ} (A : Matrix (Fin m) (Fin n) D) : Matrix (Fin m) (Fin n) R :=
  fun i j => (A i j).fst

def dualMatrixSnd {m n : ℕ} (A : Matrix (Fin m) (Fin n) D) : Matrix (Fin m) (Fin n) R :=
  fun i j => (A i j).snd

omit [CommRing R] in
theorem dualMatrix_fst {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) :
    dualMatrixFst (dualMatrix A B)=A := rfl

omit [CommRing R] in
theorem dualMatrix_snd {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) :
    dualMatrixSnd (dualMatrix A B)=B := rfl

theorem dualMatrixFst_mul {m n l : ℕ} (A : Matrix (Fin m) (Fin n) D) (B : Matrix (Fin n) (Fin l) D) :
    dualMatrixFst (A*B)=dualMatrixFst A * dualMatrixFst B := by
  ext i j
  simp [dualMatrixFst,Matrix.mul_apply,TrivSqZeroExt.fst_sum]

theorem dualMatrixSnd_mul {m n l : ℕ} (A : Matrix (Fin m) (Fin n) D) (B : Matrix (Fin n) (Fin l) D) :
    dualMatrixSnd (A*B)=dualMatrixFst A * dualMatrixSnd B + dualMatrixSnd A * dualMatrixFst B := by
  ext i j
  simp [dualMatrixFst,dualMatrixSnd,Matrix.mul_apply,TrivSqZeroExt.snd_sum,TrivSqZeroExt.snd_mul,
    smul_eq_mul,Finset.sum_add_distrib,MulOpposite.smul_eq_mul_unop]

omit [CommRing R] in
theorem dualMatrixFst_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) D) :
    dualMatrixFst A.transpose=(dualMatrixFst A).transpose := rfl

omit [CommRing R] in
theorem dualMatrixSnd_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) D) :
    dualMatrixSnd A.transpose=(dualMatrixSnd A).transpose := rfl

theorem dualMatrix_one {m : ℕ} :
    dualMatrix (1 : Matrix (Fin m) (Fin m) R) 0=(1 : Matrix (Fin m) (Fin m) D) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext <;> by_cases h : i=j <;> simp [dualMatrix,Matrix.one_apply,h]

theorem dualMatrix_perturb {m : ℕ} (X : Matrix (Fin m) (Fin m) R) :
    (1+(TrivSqZeroExt.inr (1:R) : D) • X.map (TrivSqZeroExt.inlHom R R))=dualMatrix 1 X := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · by_cases h : i=j <;> simp [dualMatrix,Matrix.one_apply,h]
  · by_cases h : i=j <;> simp [dualMatrix,Matrix.one_apply,h,TrivSqZeroExt.snd_mul,
      MulOpposite.smul_eq_mul_unop]

def matrixSpanTangent {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) R)
    (X : Matrix (Fin m) (Fin m) R) (Y : Matrix (Fin n) (Fin n) R)
    (i : Fin m) (j l : Fin n) : R :=
  (∑ a,X a i * A a j l)+(∑ a, (Y a j * A i a l + A i j a * Y a l))

theorem matrixSpan_dual {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) R)
    (X : Matrix (Fin m) (Fin m) R) (Y : Matrix (Fin n) (Fin n) R)
    (i : Fin m) (j l : Fin n) :
    (matrixSpanPolynomial (fun a=>dualMatrix (A a) 0) (dualMatrix 1 X) (dualMatrix 1 Y) i j l).snd =
      matrixSpanTangent A X Y i j l := by
  let B := ∑ a : Fin m, (dualMatrix 1 X) a i • dualMatrix (A a) 0
  have h0 : dualMatrixFst B=A i := by
    ext j l
    simp only [B,dualMatrixFst,Matrix.sum_apply,TrivSqZeroExt.fst_sum]
    change (∑ a : Fin m, ((dualMatrix 1 X a i) * (dualMatrix (A a) 0 j l)).fst) = A i j l
    change (∑ a : Fin m, (1 : Matrix (Fin m) (Fin m) R) a i * A a j l) = A i j l
    simp [Matrix.one_apply]
  have h1 : dualMatrixSnd B=∑ a : Fin m, X a i • A a := by
    ext j l
    simp only [B,dualMatrixSnd,Matrix.sum_apply,TrivSqZeroExt.snd_sum]
    change (∑ a : Fin m, ((dualMatrix 1 X a i) * (dualMatrix (A a) 0 j l)).snd) = _
    apply Finset.sum_congr rfl
    intro a _
    rw [TrivSqZeroExt.snd_mul,Matrix.smul_apply]
    simp [dualMatrix,MulOpposite.smul_eq_mul_unop,smul_eq_mul,mul_comm]
  change dualMatrixSnd ((dualMatrix 1 Y).transpose*B*dualMatrix 1 Y) j l = _
  rw [dualMatrixSnd_mul,dualMatrixSnd_mul,dualMatrixFst_mul,dualMatrixFst_transpose,
    dualMatrixSnd_transpose,dualMatrix_fst,dualMatrix_snd,h0,h1,transpose_one,one_mul,
    one_mul,mul_one]
  simp [matrixSpanTangent,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,Finset.sum_add_distrib]
  ring

theorem dualSLChart {s : ℕ} (j : SLChartIndex s) :
    slChart (Finset.univ (α:=SLChartIndex s)).toList (fun i=>if i=j then (TrivSqZeroExt.inr (1:R) : D) else 0) =
      dualMatrix 1 (slChartTangent (R:=R) j) := by
  rw [slChart_at_vector _ (Finset.nodup_toList _) j (Finset.mem_toList.mpr (Finset.mem_univ _)),
    ←slChartTangent_map' (TrivSqZeroExt.inlHom R R),dualMatrix_perturb]

end SelmerRank
