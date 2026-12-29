import SelmerRank.CubicInvariantTransform
import SelmerRank.LocalPolynomialLift

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

/-- At a first-coordinate zero, the discriminant vanishes to second
order in the two tangent coefficients, including in residue rings. -/
theorem cubic_disc_zero_first_square {R : Type} [CommRing R] (a : Fin 10 → R)
    (h0 : a 0 = 0) (h11 : a 1 ^ 2 = 0) (h12 : a 1 * a 2 = 0) (h22 : a 2 ^ 2 = 0) :
    ternaryCubicDiscriminant a = 0 := by
  let d := a 4^2-4*a 3*a 5
  let u := -24*a 5^2*a 6+12*a 4*a 5*a 7-4*a 4^2*a 8-8*a 3*a 5*a 8+12*a 3*a 4*a 9
  let w := 12*a 4*a 5*a 6-4*a 4^2*a 7-8*a 3*a 5*a 7+12*a 3*a 4*a 8-24*a 3^2*a 9
  let b := a 1*u+a 2*w
  have hb : b^2 = 0 := by
    dsimp only [b]
    rw [add_sq,mul_pow,mul_pow,h11,h22,
      show 2*(a 1*u)*(a 2*w) = 2*(a 1*a 2)*(u*w) by ring,h12]
    ring
  have hx (c : R) : a 1 * (a 2 * c) = 0 := by rw [←mul_assoc,h12,zero_mul]
  have h4 : ternaryCubic_c4 a = d^2 + 2*b := by
    simp only [ternaryCubic_c4,d,u,w,b,h0,h11,h22,mul_assoc,hx,zero_mul,mul_zero,add_zero]
    ring
  have hc : a 1^3 = 0 := by rw [pow_succ,h11,zero_mul]
  have hc' : a 2^3 = 0 := by rw [pow_succ,h22,zero_mul]
  have h6 : ternaryCubic_c6 a = -d^3 - 3*d*b := by
    simp only [ternaryCubic_c6,d,u,w,b,h0,h11,h22,hc,hc',mul_assoc,hx,zero_mul,mul_zero,add_zero]
    ring
  rw [ternaryCubic_discriminant_invariants,h4,h6]
  linear_combination (-24*d^2-64*b)*hb

end SelmerRank
