import SelmerRank.HigherSwanThreeOgg

/-! Integral interpolation of the tangent displacement. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve Polynomial
namespace SelmerRank.HigherRecord
variable {A : Type} [CommRing A] (W : WeierstrassCurve A)

def swanTangent (x y a b : A) : A :=
  swanPartialX W x y * (a-x) + swanPartialY W x y * (b-y)

theorem swan_tangent_remainder (x y a b : A) (h : W.toAffine.Equation x y)
    (h' : W.toAffine.Equation a b) :
    let u := a-x
    let v := b-y
    swanTangent W x y a b = (3*x+W.a₂)*u^2 + u^3 - W.a₁*u*v - v^2 := by
  dsimp only
  rw [Affine.equation_iff'] at h h'
  simp only [swanTangent,swanPartialX,swanPartialY,toAffine] at h h' ⊢
  linear_combination h' - h

theorem swan_tangent_polynomial (x y t : A) (P Q : A[X]) (hp : P.eval t = x) (hq : Q.eval t = y) :
    ∃ U : A[X], U.eval t = 0 ∧ ∀ a : A, W.toAffine.Equation (P.eval a) (Q.eval a) →
      W.toAffine.Equation x y → (a-t)*U.eval a = swanTangent W x y (P.eval a) (Q.eval a) := by
  obtain ⟨R,hR⟩ := (X_sub_C_dvd_sub_C_eval : X - C t ∣ P - C (P.eval t))
  obtain ⟨S,hS⟩ := (X_sub_C_dvd_sub_C_eval : X - C t ∣ Q - C (Q.eval t))
  refine ⟨(X-C t)*(C (3*x+W.a₂)*R^2 + (X-C t)*R^3 - C W.a₁*R*S - S^2),by simp,?_⟩
  intro a ha h
  have h₁ := congrArg (eval a) hR
  have h₂ := congrArg (eval a) hS
  rw [eval_sub,eval_C,hp,eval_mul,eval_sub,eval_X,eval_C] at h₁
  rw [eval_sub,eval_C,hq,eval_mul,eval_sub,eval_X,eval_C] at h₂
  rw [swan_tangent_remainder W x y _ _ h ha,h₁,h₂]
  simp only [eval_mul,eval_sub,eval_X,eval_C,eval_add,eval_pow]
  ring


theorem swan_tangent_displacement (x y a b : A) (h : W.toAffine.Equation x y)
    (h' : W.toAffine.Equation a b) (hr : W.Ψ₃.eval x = 0) :
    let r := swanTangent W x y a b
    r*(r+swanShiftT W x+swanShiftC W x*(a-x)) = swanShiftT W x*(a-x)^3 := by
  dsimp only
  rw [swan_shift_square W x y h]
  have e := swan_flex_displacement W x y (a-x) (b-y) h
    (by rwa [add_sub_cancel,add_sub_cancel]) hr
  exact e


theorem swan_tangent_neg (x y : A) (h : W.toAffine.Equation x y) :
    swanTangent W x y x (W.toAffine.negY x y) = -swanShiftT W x := by
  rw [swan_shift_square W x y h]
  simp only [swanTangent,swanPartialY,Affine.negY,toAffine]
  ring

end SelmerRank.HigherRecord
