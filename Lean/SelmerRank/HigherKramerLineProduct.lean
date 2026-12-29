import SelmerRank.ShortPointCoordinates

/-! Evaluating the line through two points on a short Weierstrass
curve at a root of the cubic gives a product of three differences. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]

theorem kramer_line_product (a b r x y z m : F)
    (hr : r^3+a*r+b = 0) (hx : y^2 = x^3+a*x+b)
    (hs : 2*m*y = 3*x^2+a-(x-z)*(2*x+z-m^2)) :
    (y+m*(r-x))^2 = (x-r)*(z-r)*(m^2-x-z-r) := by
  linear_combination hx + hr + (r-x)*hs

theorem kramer_line_secant (a b r x y z t : F)
    (hr : r^3+a*r+b = 0) (hx : y^2 = x^3+a*x+b) (hz : t^2 = z^3+a*z+b)
    (hn : x ≠ z) :
    let m := (y-t)/(x-z)
    (y+m*(r-x))^2 = (x-r)*(z-r)*(m^2-x-z-r) := by
  dsimp
  let m := (y-t)/(x-z)
  have hm : y-t = m*(x-z) := (div_mul_cancel₀ _ (sub_ne_zero.mpr hn)).symm
  have hs : 2*m*y = 3*x^2+a-(x-z)*(2*x+z-m^2) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hx - hz - (y+t-m*(x-z))*hm
  exact kramer_line_product a b r x y z m hr hx hs

theorem kramer_line_tangent (a b r x y : F)
    (hr : r^3+a*r+b = 0) (hx : y^2 = x^3+a*x+b)
    (hn : 2*y ≠ 0) :
    let m := (3*x^2+a)/(2*y)
    (y+m*(r-x))^2 = (x-r)^2*(m^2-2*x-r) := by
  dsimp
  let m := (3*x^2+a)/(2*y)
  have hs : 2*m*y = 3*x^2+a-(x-x)*(2*x+x-m^2) := by
    rw [sub_self,zero_mul,sub_zero,show 2*m*y = m*(2*y) by ring]
    exact div_mul_cancel₀ _ hn
  rw [pow_two (x-r),show m^2-2*x-r = m^2-x-x-r by ring]
  exact kramer_line_product a b r x y x m hr hx hs

end SelmerRank.HigherRecord

