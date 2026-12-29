import SelmerRank.HigherSLChartDerivative
import SelmerRank.QuadricChartLinear

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

/-- Matrix of the actual alternating-matrix span representation. -/
def pfaffianActionMatrix (g h : Matrix (Fin 5) (Fin 5) R) : Matrix (Fin 50) (Fin 50) R :=
  fun i j=>let p := pfaffianTorusIndex i
    matrixSpanPolynomial (pfaffianCoordinateMatrices (Pi.single j 1)) g h p.1 p.2.1 p.2.2

theorem pfaffianCoordinateMatrices_sum (a : Fin 50→R) :
    pfaffianCoordinateMatrices a=∑ i,a i • pfaffianCoordinateMatrices (Pi.single i 1) := by
  funext m j k
  simp only [Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases j <;> fin_cases k <;>
    simp [pfaffianCoordinateMatrices,pfaffianCoordinateEntry,Pi.single_apply]

theorem pfaffianActionMatrix_mulVec (a : Fin 50→R) (g h : Matrix (Fin 5) (Fin 5) R) (i : Fin 50) :
    (pfaffianActionMatrix g h *ᵥ a) i =
      let p := pfaffianTorusIndex i
      matrixSpanPolynomial (pfaffianCoordinateMatrices a) g h p.1 p.2.1 p.2.2 := by
  let A := fun j : Fin 50=>pfaffianCoordinateMatrices (Pi.single j (1:R))
  let p := pfaffianTorusIndex i
  have he : (∑ l,g l p.1 • (∑ j,a j • A j l)) =
      ∑ j,a j • (∑ l,g l p.1 • A j l) := by
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_comm]
  have ha : pfaffianCoordinateMatrices a=∑ j,a j • A j := pfaffianCoordinateMatrices_sum a
  rw [ha]
  unfold matrixSpanPolynomial
  simp only [Finset.sum_apply,Pi.smul_apply]
  change (pfaffianActionMatrix g h *ᵥ a) i =
    (h.transpose*(∑ l,g l p.1 • (∑ j,a j • A j l))*h) p.2.1 p.2.2
  rw [he,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    pfaffianActionMatrix,matrixSpanPolynomial,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem pfaffianActionMatrix_map {S : Type} [CommRing S] (φ : R→+*S)
    (g h : Matrix (Fin 5) (Fin 5) R) :
    (pfaffianActionMatrix g h).map φ=pfaffianActionMatrix (g.map φ) (h.map φ) := by
  ext i j
  change ((matrixSpanPolynomial (pfaffianCoordinateMatrices (Pi.single j 1)) g h
    (pfaffianTorusIndex i).1).map φ) (pfaffianTorusIndex i).2.1 (pfaffianTorusIndex i).2.2=_
  rw [matrixSpanPolynomial_map]
  have he : (fun i=>φ ((Pi.single j (1:R) : Fin 50→R) i))=Pi.single j 1 := by
    funext i
    by_cases h : i=j <;> simp [h]
  simp_rw [←pfaffianCoordinateMatrices_map,he]
  rfl

theorem pfaffianActionMatrix_field {k : Type} [Field k] (a : Fin 50→k)
    (g h : Matrix (Fin 5) (Fin 5) k) :
    pfaffianActionMatrix g h *ᵥ a=pfaffianVectorTransform a g h := by
  funext i
  rw [pfaffianActionMatrix_mulVec]
  rfl

theorem pfaffianTensor_of_coefficients_two_ne_zero {F : Type} [Field F] (h₂ : (2:F)≠0)
    (A : Fin 5→Matrix (Fin 5) (Fin 5) F)
    (hA : ∀ i,(A i).transpose= -A i) :
    pfaffianCoordinateMatrices (pfaffianTensorCoefficients A)=A := by
  have hs (i j k : Fin 5) : A i k j= -A i j k :=
    congrArg (fun M : Matrix (Fin 5) (Fin 5) F=>M j k) (hA i)
  have hz (i j : Fin 5) : A i j j=0 := by
    have he := hs i j j
    have hh : (2:F)*A i j j=0 := by linear_combination he
    exact (mul_eq_zero.mp hh).resolve_left h₂
  have he (i : Fin 5) (k : Fin 10) : pfaffianCoordinateEntry (pfaffianTensorCoefficients A) i k=
      A i (pfaffianIndexPair k).1 (pfaffianIndexPair k).2 := by
    unfold pfaffianCoordinateEntry pfaffianTensorCoefficients pfaffianTorusIndex
    have h1 : (⟨(10*i.val+k.val)/10,by omega⟩ : Fin 5)=i := Fin.ext (by dsimp; omega)
    have h2 : (⟨(10*i.val+k.val)%10,by omega⟩ : Fin 10)=k := Fin.ext (by dsimp; omega)
    rw [h1,h2]
  funext i
  apply Matrix.ext
  intro j k
  fin_cases j <;> fin_cases k <;>
    simp [pfaffianCoordinateMatrices,he,pfaffianIndexPair] <;> first | exact (hz _ _).symm | exact (hs _ _ _).symm

theorem pfaffianVectorTransform_tensor_two_ne_zero {k : Type} [Field k] (h₂ : (2:k)≠0)
    (a : Fin 50→k) (g h : Matrix (Fin 5) (Fin 5) k) :
    pfaffianCoordinateMatrices (pfaffianVectorTransform a g h)=matrixSpanTransform (pfaffianCoordinateMatrices a) g h := by
  apply pfaffianTensor_of_coefficients_two_ne_zero h₂
  intro i
  simpa only [neg_one_smul] using matrixSpanTransform_transpose (pfaffianCoordinateMatrices a) g h (-1)
    (fun i=>by rw [neg_one_smul,pfaffianCoordinateMatrices_skew]) i

theorem pfaffianVectorTransform_mul_two_ne_zero {k : Type} [Field k] (h₂ : (2:k)≠0)
    (a : Fin 50→k) (g g' h h' : Matrix (Fin 5) (Fin 5) k) :
    pfaffianVectorTransform (pfaffianVectorTransform a g h) g' h'=pfaffianVectorTransform a (g*g') (h*h') := by
  unfold pfaffianVectorTransform
  rw [show pfaffianCoordinateMatrices (pfaffianTensorCoefficients (matrixSpanTransform (pfaffianCoordinateMatrices a) g h))=
    matrixSpanTransform (pfaffianCoordinateMatrices a) g h from pfaffianVectorTransform_tensor_two_ne_zero h₂ a g h,
    matrixSpanTransform_mul]

theorem pfaffianActionMatrix_mul_field {k : Type} [Field k] (h₂ : (2:k)≠0)
    (g g' h h' : Matrix (Fin 5) (Fin 5) k) :
    pfaffianActionMatrix g' h' * pfaffianActionMatrix g h=pfaffianActionMatrix (g*g') (h*h') := by
  ext i j
  have he (a : Fin 50→k) : (pfaffianActionMatrix g' h' * pfaffianActionMatrix g h) *ᵥ a=
      pfaffianActionMatrix (g*g') (h*h') *ᵥ a := by
    rw [←mulVec_mulVec,pfaffianActionMatrix_field,pfaffianActionMatrix_field,
      pfaffianVectorTransform_mul_two_ne_zero h₂,pfaffianActionMatrix_field]
  have hd := congrFun (he (Pi.single j 1)) i
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,Finset.sum_ite_eq'] using hd

theorem pfaffianActionMatrix_one_field {k : Type} [Field k] :
    pfaffianActionMatrix (1 : Matrix (Fin 5) (Fin 5) k) 1=1 := by
  ext i j
  have he := congrFun (pfaffianActionMatrix_field (Pi.single j (1:k)) 1 1) i
  rw [pfaffianVectorTransform_one] at he
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,Finset.sum_ite_eq',Matrix.one_apply] using he

end SelmerRank
