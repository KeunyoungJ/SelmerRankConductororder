import SelmerRank.HigherSwanFlex

/-! Invariants after moving a torsion abscissa to the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve Polynomial
namespace SelmerRank.HigherRecord
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)

def swanShiftT (x : R) := 4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆

def swanShiftC (x : R) := 6*x^2 + W.b₂*x + W.b₄

def swanShiftD (x : R) := 12*x + W.b₂

theorem swan_shift_relation (x : R) :
    swanShiftD W x * swanShiftT W x - (swanShiftC W x)^2 = 4 * W.Ψ₃.eval x := by
  simp only [swanShiftD,swanShiftT,swanShiftC,Ψ₃,eval_add,eval_mul,eval_X,eval_pow,
    eval_C,eval_ofNat,b₂,b₄,b₆,b₈]
  ring

theorem swan_shift_delta (x : R) :
    W.Δ = (36*swanShiftC W x - (swanShiftD W x)^2)*W.Ψ₃.eval x +
      (swanShiftC W x)^3 - 27*(swanShiftT W x)^2 := by
  simp only [swanShiftD,swanShiftT,swanShiftC,Ψ₃,eval_add,eval_mul,eval_X,eval_pow,
    eval_C,eval_ofNat,Δ,b₂,b₄,b₆,b₈]
  ring

theorem swan_shift_square (x y : R) (h : W.toAffine.Equation x y) :
    swanShiftT W x = (swanPartialY W x y)^2 := by
  rw [Affine.equation_iff'] at h
  simp only [swanShiftT,swanPartialY,toAffine,b₂,b₄,b₆] at h ⊢
  linear_combination -4 * h

theorem swan_shift_diff (x t : R) :
    swanShiftT W (x+t) - swanShiftT W x =
      t*(4*t^2 + swanShiftD W x*t + 2*swanShiftC W x) := by
  unfold swanShiftT swanShiftD swanShiftC
  ring

theorem swan_three_discriminant {F : Type} [Field F] [CharZero F] (V : WeierstrassCurve F)
    (x y z : F) (hx : swanShiftT V x = 0) (hy : swanShiftT V y = 0) (hz : swanShiftT V z = 0)
    (hxy : y ≠ x) (hxz : z ≠ x) (hyz : y ≠ z) :
    V.Δ = 16 * ((y-x)*(z-x)*(y-z))^2 := by
  let u := y-x
  let v := z-x
  have h (t : F) (ht : t ≠ x) (he : swanShiftT V t = 0) :
      4*(t-x)^2 + swanShiftD V x*(t-x) + 2*swanShiftC V x = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr ht)
    rw [←swan_shift_diff,add_sub_cancel,he,hx,sub_self]
  have h₁ := h y hxy hy
  have h₂ := h z hxz hz
  have hd : swanShiftD V x = -4*(u+v) := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr hyz))
    dsimp only [u,v]
    linear_combination h₁ - h₂
  have hc : swanShiftC V x = 2*u*v := by
    dsimp only [u,v] at hd ⊢
    linear_combination (h₁ - (y-x)*hd)/2
  have hr := swan_shift_relation V x
  rw [hx,hd,hc] at hr
  rw [swan_shift_delta V x,hx,hd,hc,show y-z = u-v by unfold u v; ring]
  linear_combination -((36*(2*u*v)-(-4*(u+v))^2)/4)*hr

end SelmerRank.HigherRecord
