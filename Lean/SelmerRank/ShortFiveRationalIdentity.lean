import SelmerRank.ShortFiveDivisionPolynomials

set_option autoImplicit false
noncomputable section

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F]

/-- Algebraic identity for the secant of the double and triple of a
point. The abbreviated quantities here are the cubic right hand side,
the tangent numerator, and the third, fourth and fifth division factors. -/
theorem shortFiveRationalIdentity (x y g d p t q : F)
    (hy : y≠0) (hp : p≠0) (hq : q≠0)
    (hg : y^2=g) (ht : t=d*p-8*g^2) (hQ : q=32*g^2*t-p^3) :
    x-2*(-d/(2*y)+8*y*g/p)*(t*p^2/(y*q))+(t*p^2/(y*q))^2 =
      (x*q^2-8*g*t*p*(q-4*t^2))/q^2 := by
  have hg0 : g≠0 := hg ▸ pow_ne_zero _ hy
  have he : d*p*q-16*g^2*q+t*p^3= -8*g^2*(q-4*t^2) := by
    linear_combination -q*ht+t*hQ
  calc
    _ = x+(t*p/(g*q^2))*(d*p*q-16*g^2*q+t*p^3) := by
      rw [← hg]
      field_simp [hy,hp,hq]
      ring
    _ = _ := by
      rw [he]
      field_simp [hg0,hq]
      ring

end SelmerRank
