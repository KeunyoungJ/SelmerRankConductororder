import SelmerRank.HigherReductionPole

/-! The chord in the chart at infinity. Its normalized slope follows
from the divided differences of the homogeneous Weierstrass equation. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank.HigherRecord
variable {L : Type} [Field L] (E : WeierstrassCurve L)

def formalN (t z u : L) :=
  E.a₁*z-(t^2+t*u+u^2)-E.a₂*(t+u)*z-E.a₄*z^2

def formalD (u z v : L) :=
  1+E.a₁*u+E.a₃*(z+v)-E.a₂*u^2-E.a₄*u*(z+v)-E.a₆*(z^2+z*v+v^2)

def formalCurve (t z : L) :=
  z+E.a₁*t*z+E.a₃*z^2-t^3-E.a₂*t^2*z-E.a₄*t*z^2-E.a₆*z^3

theorem formal_divided (t z u v : L) :
    formalCurve E t z - formalCurve E u v =
      (t-u)*formalN E t z u + (z-v)*formalD E u z v := by
  unfold formalCurve formalN formalD
  ring

theorem formal_point (x y : L) (hy : y ≠ 0) (h : E.toAffine.Equation x y) :
    formalCurve E (x/y) y⁻¹ = 0 := by
  rw [Affine.equation_iff] at h
  unfold formalCurve
  field_simp
  linear_combination h

theorem formal_tangent (x y m : L) (hy : y ≠ 0) (h : E.toAffine.Equation x y)
    (ht : m*(y-E.toAffine.negY x y) = 3*x^2+2*E.a₂*x+E.a₄-E.a₁*y) :
    formalD E (x/y) y⁻¹ y⁻¹ * m = formalN E (x/y) y⁻¹ (x/y) * (y-m*x) := by
  rw [Affine.equation_iff] at h
  unfold formalD formalN
  rw [Affine.negY] at ht
  field_simp
  linear_combination -y*ht + 3*m*h

theorem formal_secant (x y u v m : L) (hy : y ≠ 0) (hv : v ≠ 0)
    (h : E.toAffine.Equation x y) (h' : E.toAffine.Equation u v)
    (hn : x ≠ u) (hm : m*(x-u) = y-v) :
    formalD E (u/v) y⁻¹ v⁻¹ * m = formalN E (x/y) y⁻¹ (u/v) * (y-m*x) := by
  have he := formal_divided E (x/y) y⁻¹ (u/v) v⁻¹
  rw [formal_point E _ _ hy h,formal_point E _ _ hv h',sub_self] at he
  have ht : x/y-u/v = (x-u)*(y-m*x)/(y*v) := by
    field_simp
    linear_combination x*hm
  have hz : y⁻¹-v⁻¹ = -(x-u)*m/(y*v) := by
    field_simp
    linear_combination hm
  rw [ht,hz] at he
  have h₀ := mul_ne_zero hy hv
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_comm,div_eq_zero_iff] at he
  linear_combination -(he.resolve_right h₀)

theorem formal_chord (x y u v : L) (hy : y ≠ 0) (hv : v ≠ 0)
    (h : E.toAffine.Equation x y) (h' : E.toAffine.Equation u v)
    (hn : ¬(x=u ∧ y=E.toAffine.negY u v)) :
    let m := E.toAffine.slope x u y v
    formalD E (u/v) y⁻¹ v⁻¹ * m = formalN E (x/y) y⁻¹ (u/v) * (y-m*x) := by
  by_cases he : x = u
  · subst u
    have hg : y ≠ E.toAffine.negY x v := fun e => hn ⟨rfl,e⟩
    have hs : y = v := Affine.Y_eq_of_Y_ne h h' rfl hg
    subst v
    apply formal_tangent E x y _ hy h
    rw [Affine.slope_of_Y_ne rfl hg,div_mul_cancel₀ _ (sub_ne_zero.mpr hg)]
  · apply formal_secant E x y u v _ hy hv h h' he
    rw [Affine.slope_of_X_ne he,div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

theorem formal_vieta (x y u v : L) (h : E.toAffine.Equation x y)
    (h' : E.toAffine.Equation u v) (hn : ¬(x=u ∧ y=E.toAffine.negY u v)) :
    let m := E.toAffine.slope x u y v
    let b := y-m*x
    let p := E.toAffine.addX x u m
    let q := E.toAffine.negAddY x u y m
    y*v*q = b^3-E.a₂*b^2*m+E.a₄*b*m^2-E.a₆*m^3 ∧
      x*v*q+u*y*q+p*y*v =
        -E.a₁*m*b^2-E.a₂*b^2+E.a₃*m^2*b+2*E.a₄*m*b-3*E.a₆*m^2 := by
  intro m b p q
  have he := Affine.addPolynomial_slope h h' hn
  rw [Affine.addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at he
  have h₁ := congrArg Cubic.b he
  have h₂ := congrArg Cubic.c he
  have h₃ := congrArg Cubic.d he
  change -m^2-E.a₁*m+E.a₂ = -(x+u+p) at h₁
  change 2*x*m^2+(E.a₁*x-2*y-E.a₃)*m+(-E.a₁*y+E.a₄) = x*u+x*p+u*p at h₂
  change -x^2*m^2+(2*x*y+E.a₃*x)*m-(y^2+E.a₃*y-E.a₆) = -(x*u*p) at h₃
  have hv : v = m*u+b := by
    unfold b m
    by_cases e : x = u
    · rw [Affine.Y_eq_of_Y_ne h h' e (fun h => hn ⟨e,h⟩),e]
      ring
    · rw [Affine.slope_of_X_ne e]
      field_simp
      ring
  have hq : q = m*p+b := by unfold q b; rw [Affine.negAddY]; ring
  have hy : y = m*x+b := by unfold b; ring
  rw [hv,hq,hy]
  rw [hy] at h₂ h₃
  constructor
  · linear_combination b^2*m*h₁ - b*m^2*h₂ + m^3*h₃
  · linear_combination b^2*h₁ - 2*b*m*h₂ + 3*m^2*h₃


end SelmerRank.HigherRecord
