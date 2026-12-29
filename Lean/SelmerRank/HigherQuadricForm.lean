import SelmerRank.HigherQuadricKummer

/-! Evaluation of the two quadratic forms detects the coefficient
vector, so a polynomial identity can be used for a proper change. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup WeilPairAction
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [Field F]

def quadricForm (x : Fin 20 → F) (u : Fin 4 → F) : Fin 2 → F :=
  fun i => u ⬝ᵥ (quadricTensor x i *ᵥ u)

theorem quadric_form_transform (x : Fin 20 → F) (g : Mat 2 F) (h : Mat 4 F) (u : Fin 4 → F) :
    quadricForm (quadricVectorTransform x g h) u = g.transpose *ᵥ quadricForm x (h *ᵥ u) := by
  funext i
  unfold quadricForm
  rw [quadricVectorTransform_tensor,matrixSpanTransform,←mulVec_mulVec,←mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose,Matrix.sum_mulVec,dotProduct_sum]
  change _ = ∑ j, g j i * ((h *ᵥ u) ⬝ᵥ (quadricTensor x j *ᵥ (h *ᵥ u)))
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mulVec,dotProduct_smul]
  rfl

theorem quadric_form_injective [CharZero F] : Function.Injective (quadricForm (F:=F)) := by
  intro x y he
  apply Function.LeftInverse.injective (f:=quadricTensor) (g:=quadricTensorCoefficients) quadricTensorCoefficients_tensor
  funext i
  ext j k
  let u : Fin 4 → F := Pi.single j (1:F)
  let v : Fin 4 → F := Pi.single k (1:F)
  have h (w : Fin 4 → F) : w ⬝ᵥ (quadricTensor x i *ᵥ w) = w ⬝ᵥ (quadricTensor y i *ᵥ w) :=
    congrFun (congrFun he w) i
  have hh := h (u+v)
  rw [mulVec_add,mulVec_add,add_dotProduct,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_add,dotProduct_add,h u,h v,
    show v ⬝ᵥ (quadricTensor x i *ᵥ u) = _ from
      (show (quadricTensor x i).IsSymm from quadricTensor_symmetric x i).dotProduct_mulVec_comm,
    show v ⬝ᵥ (quadricTensor y i *ᵥ u) = _ from
      (show (quadricTensor y i).IsSymm from quadricTensor_symmetric y i).dotProduct_mulVec_comm] at hh
  have h' : u ⬝ᵥ (quadricTensor x i *ᵥ v) = u ⬝ᵥ (quadricTensor y i *ᵥ v) := by
    linear_combination hh/2
  simpa [u,v,single_dotProduct,mulVec_single_one] using h'

theorem quadric_form_lift [CharZero F] (x y : Fin 20 → F) (R : Mat 2 F) (M : Mat 4 F)
    (hd : M.det = R.det) (hr : R.det ≠ 0)
    (h : ∀ u, quadricForm y (M *ᵥ u) = R *ᵥ quadricForm x u) :
    ∃ a : Kernel F, project a • x = y ∧ a.val.2.val = M := by
  have hdet : (R⁻¹).transpose.det * M.det ^ 1 = 1 := by
    rw [det_transpose,det_nonsing_inv,Ring.inverse_eq_inv,pow_one,hd,inv_mul_cancel₀ hr]
  obtain ⟨a,ha,hb⟩ := (four F).lift (R⁻¹).transpose M hdet
  have e : quadricVectorTransform y a.val.1.val a.val.2.val = x := by
    apply quadric_form_injective
    funext u
    rw [quadric_form_transform,show a.val.1.val = _ from ha,show a.val.2.val = _ from hb,
      transpose_transpose,h,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr),one_mulVec]
  exact ⟨a,inv_smul_eq_iff.mp ((QuadricAdelicAction.smul_project a y).trans e) |>.symm,hb⟩

end SelmerRank.HigherSiegel
