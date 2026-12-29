import SelmerRank.HigherTranslationData
import SelmerRank.HigherPencilAction

/-! The two types of nonzero translations on the degree-four section.
After moving the doubled point to the origin, the two forms have
coefficients (r²,m²−2r) and the changes are explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup HigherWeilNormalized WeilPairAction
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [Field F]

def shiftedSection (D E : F) : Fin 20 → F :=
  ![0,0,0,1,-2,0,0,0,0,0,0,-D,0,0,-2*E,0,-1,2,0,0]

def shiftQuadric (u : F) : Matrix (Fin 4) (Fin 4) F :=
  !![1,0,0,0;-u,1,0,0;0,0,1,0;u^2,-2*u,0,1]

def shiftPencil (u : F) : Matrix (Fin 2) (Fin 2) F :=
  !![1,-u;0,1]

def twoMatrix (D : F) : Matrix (Fin 4) (Fin 4) F :=
  !![0,0,0,1;0,D,0,0;0,0,-D,0;D^2,0,0,0]

def fourMatrix (r m : F) : Matrix (Fin 4) (Fin 4) F :=
  !![r^2,2*m^2-2*r,2*m,1;
     r^3,-2*r^2,0,r;
     -m*r^3,0,0,m*r;
     r^4,2*m^2*r^2-2*r^3,-2*m*r^2,r^2]

theorem shifted_eq (A B u : F) (hu : u^3 + A*u + B = 0) :
    quadricVectorTransform (shiftedSection (3*u^2+A) (3*u)) (shiftPencil u) (shiftQuadric u) =
      SectionKernel.quadricSection A B := by
  have h : B = -u^3 - A*u := by linear_combination hu
  rw [h]
  unfold quadricVectorTransform
  rw [← quadricTensorCoefficients_tensor (SectionKernel.quadricSection A _)]
  apply congrArg quadricTensorCoefficients
  funext i
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [matrixSpanTransform,Fin.sum_univ_succ,Matrix.mul_apply,quadricTensor,quadricCoordinates,
      shiftedSection,shiftPencil,shiftQuadric,SectionKernel.quadricSection] <;> ring

theorem shift_det (u : F) : (shiftQuadric u).det = 1 ∧ (shiftPencil u).det = 1 := by
  constructor
  · rw [det_succ_row _ (0:Fin 4),Fin.sum_univ_four]
    simp [shiftQuadric,det_fin_three,submatrix_apply,Fin.succAbove]
  · simp [shiftPencil,det_fin_two]

theorem two_matrix_det (D : F) : (twoMatrix D).det = D^4 := by
  rw [det_succ_row _ (0:Fin 4),Fin.sum_univ_four]
  simp [twoMatrix,det_fin_three,submatrix_apply,Fin.succAbove]
  ring

theorem four_matrix_det (r m : F) : (fourMatrix r m).det = -16*m^4*r^6 := by
  rw [det_succ_row _ (2:Fin 4),Fin.sum_univ_four]
  simp [fourMatrix,det_fin_three,submatrix_apply,Fin.succAbove]
  ring


def twoPencil (D : F) : Matrix (Fin 2) (Fin 2) F := D⁻¹^2 • 1

def fourPencil (r m : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0,(-4*m^2*r^2)⁻¹;(-4*m^2*r^4)⁻¹,0]

theorem two_matrix_fixes (D E : F) (hD : D ≠ 0) :
    quadricVectorTransform (shiftedSection D E) (twoPencil D) (twoMatrix D) = shiftedSection D E := by
  apply Function.LeftInverse.injective (f:=quadricTensor) (g:=quadricTensorCoefficients) quadricTensorCoefficients_tensor
  rw [quadricVectorTransform_tensor]
  funext i
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [matrixSpanTransform,Fin.sum_univ_succ,Matrix.mul_apply,quadricTensor,quadricCoordinates,
      shiftedSection,twoPencil,twoMatrix,Matrix.one_apply] <;> field_simp [hD]

theorem four_matrix_fixes [CharZero F] (r m : F) (hr : r ≠ 0) (hm : m ≠ 0) :
    quadricVectorTransform (shiftedSection (r^2) (m^2-2*r)) (fourPencil r m) (fourMatrix r m) =
      shiftedSection (r^2) (m^2-2*r) := by
  apply Function.LeftInverse.injective (f:=quadricTensor) (g:=quadricTensorCoefficients) quadricTensorCoefficients_tensor
  rw [quadricVectorTransform_tensor]
  funext i
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [matrixSpanTransform,Fin.sum_univ_succ,Matrix.mul_apply,quadricTensor,quadricCoordinates,
      shiftedSection,fourPencil,fourMatrix] <;> field_simp [hr,hm] <;> ring_nf <;> simp

theorem two_character (D : F) (hD : D ≠ 0) :
    (twoPencil D).det * (twoMatrix D).det = 1 := by
  rw [two_matrix_det,twoPencil,det_smul,det_one,Fintype.card_fin]
  field_simp

theorem four_character [CharZero F] (r m : F) (hr : r ≠ 0) (hm : m ≠ 0) :
    (fourPencil r m).det * (fourMatrix r m).det = 1 := by
  rw [four_matrix_det,fourPencil,det_fin_two]
  simp
  field_simp
  ring


theorem shift_inverse (u : F) :
    shiftQuadric u * shiftQuadric (-u) = 1 ∧ shiftQuadric (-u) * shiftQuadric u = 1 ∧
    shiftPencil u * shiftPencil (-u) = 1 ∧ shiftPencil (-u) * shiftPencil u = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shiftQuadric,Matrix.mul_apply,Fin.sum_univ_four]; ring
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shiftQuadric,Matrix.mul_apply,Fin.sum_univ_four]; ring
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [shiftPencil,Matrix.mul_apply,Fin.sum_univ_two]

theorem shifted_stabilizer [CharZero F] (A B u : F) (hu : u^3 + A*u + B = 0)
    (M : Matrix (Fin 2) (Fin 2) F) (H : Matrix (Fin 4) (Fin 4) F)
    (hdet : M.det*H.det = 1)
    (h : quadricVectorTransform (shiftedSection (3*u^2+A) (3*u)) M H = shiftedSection (3*u^2+A) (3*u)) :
    ∃ a : Kernel F, project a • SectionKernel.quadricSection A B = SectionKernel.quadricSection A B ∧
      a.val.1.val = shiftPencil (-u) * M * shiftPencil u ∧
      a.val.2.val = shiftQuadric (-u) * H * shiftQuadric u := by
  let C := four F
  obtain ⟨a,ha,hb⟩ := C.lift (shiftPencil (-u) * M * shiftPencil u)
    (shiftQuadric (-u) * H * shiftQuadric u) (by
      simp only [det_mul,(shift_det _).1,(shift_det _).2,one_mul,mul_one,pow_one,hdet])
  refine ⟨a,?_,ha,hb⟩
  have he : (project a)⁻¹ • SectionKernel.quadricSection A B = SectionKernel.quadricSection A B := by
    rw [QuadricAdelicAction.smul_project]
    change quadricVectorTransform _ (C.span a) (C.quad a) = _
    rw [ha,hb,←shifted_eq A B u hu,quadricVectorTransform_mul,
      ←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,(shift_inverse u).2.2.1,
      (shift_inverse u).1,one_mul,one_mul,←quadricVectorTransform_mul,h]
  exact (congrArg (fun x => project a • x) he.symm).trans (smul_inv_smul _ _)


theorem two_stabilizer [CharZero F] (A B u : F) (hu : u^3 + A*u + B = 0)
    (hD : 3*u^2+A ≠ 0) :
    ∃ a : Kernel F, project a • SectionKernel.quadricSection A B = SectionKernel.quadricSection A B ∧
      a.val.1.val = shiftPencil (-u) * twoPencil (3*u^2+A) * shiftPencil u ∧
      a.val.2.val = shiftQuadric (-u) * twoMatrix (3*u^2+A) * shiftQuadric u :=
  shifted_stabilizer A B u hu _ _ (two_character _ hD) (two_matrix_fixes _ _ hD)

theorem four_stabilizer [CharZero F] (A B u r m : F) (hu : u^3 + A*u + B = 0)
    (hr : r ≠ 0) (hm : m ≠ 0) (hd : r^2 = 3*u^2+A) (he : m^2-2*r = 3*u) :
    ∃ a : Kernel F, project a • SectionKernel.quadricSection A B = SectionKernel.quadricSection A B ∧
      a.val.1.val = shiftPencil (-u) * fourPencil r m * shiftPencil u ∧
      a.val.2.val = shiftQuadric (-u) * fourMatrix r m * shiftQuadric u :=
  shifted_stabilizer A B u hu _ _ (four_character r m hr hm)
    (by rw [←hd,←he]; exact four_matrix_fixes r m hr hm)


theorem two_pencil_scalar (D u : F) :
    shiftPencil (-u) * twoPencil D * shiftPencil u = D⁻¹^2 • 1 := by
  rw [twoPencil,Matrix.mul_smul,mul_one,Matrix.smul_mul,(shift_inverse u).2.2.2]

theorem four_pencil_scalar [CharZero F] (A u r m : F) (hr : r ≠ 0) (hm : m ≠ 0)
    (hd : r^2 = 3*u^2+A) :
    shiftPencil (-u) * fourPencil r m * shiftPencil u =
      (-4*m^2*r^4)⁻¹ • quarticRootTranslation A u := by
  have h : A = r^2 - 3*u^2 := by linear_combination -hd
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shiftPencil,fourPencil,quarticRootTranslation,Matrix.mul_apply,Fin.sum_univ_two] <;>
      field_simp
  ring

end SelmerRank.HigherSiegel
