import SelmerRank.HigherLocalModels
import SelmerRank.PfaffianAdelicAction

/-! Recover a coefficient vector from its alternating matrix of linear
forms and lift a change of variables to the determinant kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup WeilPairAction
attribute [local instance] PfaffianAdelicAction.action
variable {F : Type} [Field F]

def pfaffianForm (x : Fin 50 → F) (u : Fin 5 → F) : Mat 5 F :=
  pfaffianEvaluation (pfaffianCoordinateModel x) u

theorem pfaffian_form_injective : Function.Injective (pfaffianForm (F:=F)) := by
  intro x y he
  apply Function.LeftInverse.injective (f:=pfaffianCoordinateMatrices)
    (g:=pfaffianTensorCoefficients) pfaffianTensorCoefficients_tensor
  funext i
  have h := congrFun he (Pi.single i 1)
  simpa [pfaffianForm,pfaffianEvaluation,pfaffianCoordinateModel] using h

theorem pfaffian_form_transform [CharZero F] (x : Fin 50 → F) (g h : Mat 5 F)
    (u : Fin 5 → F) : pfaffianForm (pfaffianVectorTransform x g h) u =
      h.transpose * pfaffianForm x (g *ᵥ u) * h := by
  have he : pfaffianCoordinateModel (pfaffianVectorTransform x g h) =
      (pfaffianCoordinateModel x).transform h g.transpose :=
    Subtype.ext (pfaffianVectorTransform_tensor x g h)
  rw [pfaffianForm,he,HigherLocalModels.eval_span]
  rfl

theorem pfaffian_form_smul (x : Fin 50 → F) (u : Fin 5 → F) (c : F) :
    pfaffianForm x (c • u) = c • pfaffianForm x u := by
  simp only [pfaffianForm,pfaffianEvaluation,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul]

theorem pfaffian_form_lift [CharZero F] (x y : Fin 50 → F) (G H : Mat 5 F) (ω : F)
    (hω : ω ≠ 0) (hd : G.det * H.det^2 = ω^5)
    (h : ∀ u, H.transpose * pfaffianForm y (G *ᵥ u) * H = ω • pfaffianForm x u) :
    ∃ a : Kernel F, project a • x = y ∧ a.val.2.val = ω⁻¹ • G := by
  have hdet : (ω⁻¹ • G).det * H.det^2 = 1 := by
    rw [det_smul,Fintype.card_fin,mul_assoc,hd,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hω)]
  obtain ⟨a,ha,hb⟩ := (five F).lift _ H hdet
  have e : pfaffianVectorTransform y a.val.2.val a.val.1.val = x := by
    apply pfaffian_form_injective
    funext u
    rw [pfaffian_form_transform,show a.val.2.val = _ from ha,show a.val.1.val = _ from hb,
      Matrix.smul_mulVec,pfaffian_form_smul,Matrix.mul_smul,Matrix.smul_mul,h,inv_smul_smul₀ hω]
  exact ⟨a,inv_smul_eq_iff.mp ((PfaffianAdelicAction.smul_project a y).trans e) |>.symm,ha⟩

end SelmerRank.HigherSiegel
