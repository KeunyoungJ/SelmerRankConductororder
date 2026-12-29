import SelmerRank.MatrixSpanAction
import SelmerRank.QuadricRelativeInvariant
import SelmerRank.RepresentationTorusInvariance

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

def quadricTensor (a : Fin 20→F) : Fin 2→Matrix (Fin 4) (Fin 4) F :=
  fun i=>if i=0 then (quadricCoordinates a).1 else (quadricCoordinates a).2

def quadricTensorCoefficients (A : Fin 2→Matrix (Fin 4) (Fin 4) F) : Fin 20→F :=
  fun i=>let j := quadricTorusIndex i; A j.1 j.2.1 j.2.2

omit [Field F] in
theorem quadricTensor_symmetric (a : Fin 20→F) (i : Fin 2) : (quadricTensor a i).transpose=quadricTensor a i := by
  apply Matrix.ext
  intro j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

omit [Field F] in
theorem quadricTensorCoefficients_tensor (a : Fin 20→F) : quadricTensorCoefficients (quadricTensor a)=a := by
  funext i
  fin_cases i <;> rfl

omit [Field F] in
theorem quadricTensor_of_coefficients (A : Fin 2→Matrix (Fin 4) (Fin 4) F)
    (hA : ∀ i,(A i).transpose=A i) : quadricTensor (quadricTensorCoefficients A)=A := by
  have hs (i : Fin 2) (j k : Fin 4) : A i k j=A i j k :=
    congrArg (fun M : Matrix (Fin 4) (Fin 4) F=>M j k) (hA i)
  funext i
  apply Matrix.ext
  intro j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | exact hs _ _ _

def quadricVectorTransform (a : Fin 20→F) (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F) : Fin 20→F :=
  quadricTensorCoefficients (matrixSpanTransform (quadricTensor a) g h)

theorem quadricVectorTransform_tensor (a : Fin 20→F) (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F) :
    quadricTensor (quadricVectorTransform a g h)=matrixSpanTransform (quadricTensor a) g h := by
  apply quadricTensor_of_coefficients
  intro i
  simpa only [one_smul] using matrixSpanTransform_transpose (quadricTensor a) g h 1
    (fun i=>by rw [one_smul,quadricTensor_symmetric]) i

theorem quadricVectorTransform_mul (a : Fin 20→F) (g g' : Matrix (Fin 2) (Fin 2) F)
    (h h' : Matrix (Fin 4) (Fin 4) F) :
    quadricVectorTransform (quadricVectorTransform a g h) g' h'=quadricVectorTransform a (g*g') (h*h') := by
  unfold quadricVectorTransform
  rw [show quadricTensor (quadricTensorCoefficients (matrixSpanTransform (quadricTensor a) g h))=
    matrixSpanTransform (quadricTensor a) g h from quadricVectorTransform_tensor a g h,matrixSpanTransform_mul]

theorem quadricVectorTransform_one (a : Fin 20→F) : quadricVectorTransform a 1 1=a := by
  rw [quadricVectorTransform,matrixSpanTransform_one,quadricTensorCoefficients_tensor]

theorem quadricVectorTransform_diagonal (a : Fin 20→F) (g : Fin 2→F) (h : Fin 4→F) (i : Fin 20) :
    quadricVectorTransform a (Matrix.diagonal g) (Matrix.diagonal h) i=
      g (quadricTorusIndex i).1*h (quadricTorusIndex i).2.1*h (quadricTorusIndex i).2.2*a i := by
  unfold quadricVectorTransform quadricTensorCoefficients
  rw [matrixSpanTransform_diagonal]
  congr 1
  exact congrFun (quadricTensorCoefficients_tensor a) i

theorem quadricVectorTransform_relative_discriminant [CharZero F] (a : Fin 20→F)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F) (hg : g.det≠0) :
    quadricDiscriminant (quadricVectorTransform a g h)=(g.det*h.det)^12*quadricDiscriminant a := by
  have he : quadricCoordinates (quadricVectorTransform a g h)=
      quadricPairTransform (quadricCoordinates a).1 (quadricCoordinates a).2 g.transpose h := by
    change (quadricTensor (quadricVectorTransform a g h) 0,quadricTensor (quadricVectorTransform a g h) 1)=
      quadricPairTransform (quadricTensor a 0) (quadricTensor a 1) g.transpose h
    rw [matrixSpanTransform_quadric (quadricTensor a) g h,quadricVectorTransform_tensor]
  unfold quadricDiscriminant
  rw [he,quadricPairTransform_relative_discriminant _ _ _ _ (by simpa using hg),Matrix.det_transpose]

def pfaffianTensorCoefficients (A : Fin 5→Matrix (Fin 5) (Fin 5) F) : Fin 50→F :=
  fun i=>let j := pfaffianTorusIndex i; A j.1 j.2.1 j.2.2

theorem pfaffianTensorCoefficients_tensor (a : Fin 50→F) : pfaffianTensorCoefficients (pfaffianCoordinateMatrices a)=a := by
  funext i
  fin_cases i <;> rfl

theorem pfaffianTensor_of_coefficients [CharZero F] (A : Fin 5→Matrix (Fin 5) (Fin 5) F)
    (hA : ∀ i,(A i).transpose= -A i) : pfaffianCoordinateMatrices (pfaffianTensorCoefficients A)=A := by
  have hs (i j k : Fin 5) : A i k j= -A i j k :=
    congrArg (fun M : Matrix (Fin 5) (Fin 5) F=>M j k) (hA i)
  have hz (i j : Fin 5) : A i j j=0 := by
    have he := hs i j j
    linear_combination (1/2: F)*he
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

def pfaffianVectorTransform (a : Fin 50→F) (g h : Matrix (Fin 5) (Fin 5) F) : Fin 50→F :=
  pfaffianTensorCoefficients (matrixSpanTransform (pfaffianCoordinateMatrices a) g h)

theorem pfaffianVectorTransform_tensor [CharZero F] (a : Fin 50→F) (g h : Matrix (Fin 5) (Fin 5) F) :
    pfaffianCoordinateMatrices (pfaffianVectorTransform a g h)=matrixSpanTransform (pfaffianCoordinateMatrices a) g h := by
  apply pfaffianTensor_of_coefficients
  intro i
  simpa only [neg_one_smul] using matrixSpanTransform_transpose (pfaffianCoordinateMatrices a) g h (-1)
    (fun i=>by rw [neg_one_smul,pfaffianCoordinateMatrices_skew]) i

theorem pfaffianVectorTransform_mul [CharZero F] (a : Fin 50→F) (g g' h h' : Matrix (Fin 5) (Fin 5) F) :
    pfaffianVectorTransform (pfaffianVectorTransform a g h) g' h'=pfaffianVectorTransform a (g*g') (h*h') := by
  unfold pfaffianVectorTransform
  rw [show pfaffianCoordinateMatrices (pfaffianTensorCoefficients (matrixSpanTransform (pfaffianCoordinateMatrices a) g h))=
    matrixSpanTransform (pfaffianCoordinateMatrices a) g h from pfaffianVectorTransform_tensor a g h,matrixSpanTransform_mul]

theorem pfaffianVectorTransform_one (a : Fin 50→F) : pfaffianVectorTransform a 1 1=a := by
  rw [pfaffianVectorTransform,matrixSpanTransform_one,pfaffianTensorCoefficients_tensor]

theorem pfaffianVectorTransform_diagonal (a : Fin 50→F) (g h : Fin 5→F) (i : Fin 50) :
    pfaffianVectorTransform a (Matrix.diagonal g) (Matrix.diagonal h) i=
      g (pfaffianTorusIndex i).1*h (pfaffianTorusIndex i).2.1*h (pfaffianTorusIndex i).2.2*a i := by
  unfold pfaffianVectorTransform pfaffianTensorCoefficients
  rw [matrixSpanTransform_diagonal]
  congr 1
  exact congrFun (pfaffianTensorCoefficients_tensor a) i

/-- Published relative discriminant identity for the actual Pfaffian
determinant, Fisher Theorem 4.4 and the formula following Algorithm 8.5.
The order of the two factors here is span, then congruence. -/
def FisherPfaffianRelativeInvariantInput : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (a : Fin 50→F) (g h : Matrix (Fin 5) (Fin 5) F),
    g.det≠0→h.det≠0→pfaffianDiscriminant (pfaffianVectorTransform a g h)=
      (g.det*h.det^2)^12*pfaffianDiscriminant a

theorem FisherPfaffianRelativeInvariantInput.diagonal (h : FisherPfaffianRelativeInvariantInput) :
    FisherPfaffianDiagonalInvariantInput := by
  intro p a hp hq
  have he : pfaffianVectorTransform a (Matrix.diagonal p.1) (Matrix.diagonal p.2)=pfaffianDiagonalCoordinates p a := by
    funext i
    rw [pfaffianVectorTransform_diagonal]
    rfl
  have hh := h ℚ a (Matrix.diagonal p.1) (Matrix.diagonal p.2)
    (by rw [Matrix.det_diagonal,hp]; exact one_ne_zero) (by rw [Matrix.det_diagonal,hq]; exact one_ne_zero)
  rw [he,Matrix.det_diagonal,Matrix.det_diagonal,hp,hq,one_pow,mul_one,one_pow,one_mul] at hh
  exact hh

end SelmerRank
