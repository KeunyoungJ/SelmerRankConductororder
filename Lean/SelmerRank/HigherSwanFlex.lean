import SelmerRank.HigherSwanOrder
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree

/-! The tangent equation on a flex, with no division by a partial derivative.
The identities before the quartic factorization hold over an arbitrary commutative ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve Polynomial
namespace SelmerRank.HigherRecord
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)

def swanPartialX (x y : R) := W.a₁*y - 3*x^2 - 2*W.a₂*x - W.a₄

def swanPartialY (x y : R) := 2*y + W.a₁*x + W.a₃

theorem swan_partial_combination (x y : R) :
    W.a₁ * swanPartialY W x y - 2 * swanPartialX W x y = 6*x^2 + W.b₂*x + W.b₄ := by
  unfold swanPartialX swanPartialY b₂ b₄
  ring

theorem swan_flex_identity (x y : R) (h : W.toAffine.Equation x y) :
    (swanPartialX W x y)^2 - W.a₁ * swanPartialX W x y * swanPartialY W x y -
      (3*x + W.a₂)*(swanPartialY W x y)^2 = -W.Ψ₃.eval x := by
  rw [Affine.equation_iff'] at h
  simp only [toAffine,Ψ₃,eval_add,eval_mul,eval_X,eval_pow,eval_C,eval_ofNat,
    swanPartialX,swanPartialY,b₂,b₄,b₆,b₈] at h ⊢
  linear_combination -(W.a₁^2+12*x+4*W.a₂) * h

theorem swan_flex_derivative (x y : R) (h : W.toAffine.Equation x y) :
    W.Ψ₃.derivative.eval x = 3*(swanPartialY W x y)^2 := by
  rw [Affine.equation_iff'] at h
  simp only [toAffine,Ψ₃,derivative_add,derivative_mul,derivative_C,derivative_X_pow,
    derivative_X,derivative_ofNat,eval_add,eval_mul,eval_X,eval_pow,eval_C,eval_ofNat,
    eval_zero,eval_one,swanPartialY,b₂,b₄,b₆] at h ⊢
  linear_combination -12 * h

theorem swan_flex_displacement (x y u v : R) (h : W.toAffine.Equation x y)
    (h' : W.toAffine.Equation (x+u) (y+v)) (h₃ : W.Ψ₃.eval x = 0) :
    let a := swanPartialX W x y
    let b := swanPartialY W x y
    let r := a*u + b*v
    r * (r+b^2+(6*x^2+W.b₂*x+W.b₄)*u) = b^2*u^3 := by
  dsimp only
  have he := swan_flex_identity W x y h
  rw [h₃,neg_zero] at he
  rw [Affine.equation_iff'] at h h'
  simp only [toAffine,swanPartialX,swanPartialY,b₂,b₄] at he h h' ⊢
  linear_combination -u^2*he+(2*y+W.a₁*x+W.a₃)^2*(h'-h)


theorem swan_flex_expansion (x y : R) (h : W.toAffine.Equation x y) :
    W.Ψ₃.comp (X + C x) = 3*X^4 + C (12*x+W.b₂)*X^3 +
      3*C (6*x^2+W.b₂*x+W.b₄)*X^2 + 3*C ((swanPartialY W x y)^2)*X + C (W.Ψ₃.eval x) := by
  have e := swan_flex_derivative W x y h
  simp only [Ψ₃,derivative_add,derivative_mul,derivative_C,derivative_X_pow,derivative_X,
    derivative_ofNat,eval_add,eval_mul,eval_X,eval_pow,eval_C,eval_ofNat,eval_zero,eval_one] at e
  simp only [Ψ₃,add_comp,mul_comp,pow_comp,X_comp,C_comp,ofNat_comp,eval_add,eval_mul,eval_X,
    eval_pow,eval_C,eval_ofNat,map_add,map_mul,map_pow,map_ofNat]
  have ec := congrArg C e
  simp only [map_add,map_mul,map_pow,map_ofNat,map_natCast,map_zero,map_one] at ec
  linear_combination ec * X

theorem swan_quartic_cross (x y z t : R)
    (h₁ : -3*(x+y+z+t) = W.b₂)
    (h₂ : x*y+x*z+x*t+y*z+y*t+z*t = W.b₄)
    (h₃ : -(x*y*z+x*y*t+x*z*t+y*z*t) = W.b₆)
    (h₄ : 3*x*y*z*t = W.b₈) :
    let u := (x-z)*(y-t)
    let v := (x-t)*(y-z)
    u^2-u*v+v^2 = 0 := by
  dsimp only
  have e := W.b_relation
  linear_combination e + (x*y*z+x*y*t+x*z*t+y*z*t)*h₁ +
    (x*y+x*z+x*t+y*z+y*t+z*t+W.b₄)*h₂ - W.b₂*h₃ + 4*h₄


theorem swan_quartic_factor {F : Type} [Field F] (V : WeierstrassCurve F) (h₃ : (3:F) ≠ 0)
    (t : Fin 4 → F) (ht : Function.Injective t) (hr : ∀ i, V.Ψ₃.eval (t i) = 0) :
    V.Ψ₃ = C 3 * (X-C (t 0)) * (X-C (t 1)) * (X-C (t 2)) * (X-C (t 3)) := by
  let N := Lagrange.nodal Finset.univ t
  have hN : V.Ψ₃ = C 3 * N := by
    have hd : V.Ψ₃.degree = 4 := by
      rw [degree_eq_natDegree (V.Ψ₃_ne_zero h₃),V.natDegree_Ψ₃ h₃]
      rfl
    have hq : (C 3*N).degree = 4 := by
      rw [degree_C_mul h₃,Lagrange.degree_nodal,Finset.card_univ,Fintype.card_fin]
      rfl
    have hc : V.Ψ₃.leadingCoeff = (C 3*N).leadingCoeff := by
      unfold N
      rw [V.leadingCoeff_Ψ₃ h₃,Lagrange.nodal_monic.leadingCoeff_C_mul]
    apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq Finset.univ ht.injOn
    · rw [Finset.card_univ,Fintype.card_fin]
      change _ < (4 : WithBot ℕ)
      rw [←hd]
      exact degree_sub_lt_left (hd.trans hq.symm) (V.Ψ₃_ne_zero h₃) hc
    · intro i hi
      rw [hr,eval_mul,Lagrange.eval_nodal_at_node hi,mul_zero]
  rw [hN]; unfold N; rw [Lagrange.nodal,Fin.prod_univ_four]
  ring


theorem swan_quartic_vieta {F : Type} [Field F] (V : WeierstrassCurve F) (h₃ : (3:F) ≠ 0)
    (x y z t : F)
    (h : V.Ψ₃ = C 3 * (X-C x) * (X-C y) * (X-C z) * (X-C t)) :
    -3*(x+y+z+t) = V.b₂ ∧ x*y+x*z+x*t+y*z+y*t+z*t = V.b₄ ∧
    -(x*y*z+x*y*t+x*z*t+y*z*t) = V.b₆ ∧ 3*x*y*z*t = V.b₈ := by
  let a := x+y+z+t
  let b := x*y+x*z+x*t+y*z+y*t+z*t
  let c := x*y*z+x*y*t+x*z*t+y*z*t
  have e : V.Ψ₃ = C 3*X^4 + C (-3*a)*X^3 + C (3*b)*X^2 + C (-3*c)*X + C (3*x*y*z*t) := by
    rw [h]
    simp only [a,b,c,map_add,map_mul,map_neg,map_ofNat]
    ring
  rw [Ψ₃,←C_ofNat,←map_mul,←map_mul] at e
  have h₁ := congrArg (fun p : F[X] => p.coeff 3) e
  have h₂ := congrArg (fun p : F[X] => p.coeff 2) e
  have h₃' := congrArg (fun p : F[X] => p.coeff 1) e
  have h₄ := congrArg (fun p : F[X] => p.coeff 0) e
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₁ h₂ h₃' h₄
  norm_num at h₁ h₂ h₃' h₄
  refine ⟨by linear_combination -h₁,(h₂.resolve_right h₃).symm,?_,h₄.symm⟩
  apply mul_left_cancel₀ h₃
  linear_combination -h₃'

end SelmerRank.HigherRecord
