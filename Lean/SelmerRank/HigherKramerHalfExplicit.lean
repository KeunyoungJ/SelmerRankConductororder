import SelmerRank.ShortPointCoordinates

/-! The tangent construction for a half of a rational-abscissa point
on a short curve with a specified cubic root. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

theorem kramer_half_explicit (r : F)
    (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (s t m : F) (hs : s^2 = x-r) (ht : t^2 = x^2+x*r+r^2+W.a₄)
    (hy : s*t = -y) (hm : m^2 = 2*x+r+2*t) :
    ∃ Q : W.toAffine.Point, 2 • Q = .some x y hxy := by
  let u := t+s*m
  let l := -(s+m)
  let X := x+u
  let Y := l*u-y
  have h₁ : l^2 = 3*x+2*u := by
    unfold l u
    linear_combination hs + hm
  have h₂ : 3*x^2+W.a₄+2*y*l = u^2 := by
    unfold l u
    rw [show y = -(s*t) by linear_combination hy]
    linear_combination -ht - s^2*hm - (2*x+r)*hs
  have he := shortPoint_equation W x y hxy
  unfold shortRhs at he
  have h₃ : Y^2 = X^3+W.a₄*X+W.a₆ := by
    unfold Y X
    linear_combination he - u*h₂ + u^2*h₁
  have h₄ : 3*X^2+W.a₄ = 2*Y*l := by
    unfold X Y
    linear_combination h₂ - 2*u*h₁
  have hX : W.toAffine.Nonsingular X Y := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF] using h₃
  have hY : Y ≠ 0 := by
    intro hz
    have he' := ((Affine.nonsingular_iff' _ _).mp hX).2
    simp [hz] at he'
    rw [hz, mul_zero,zero_mul] at h₄
    exact he' (by linear_combination -h₄)
  obtain ⟨_,hQ⟩ := shortPoint_double_formula W X Y hX hY
  refine ⟨Affine.Point.some X Y hX, hQ.trans ?_⟩
  have hl : shortTangentNumerator W X / (2*Y) = l := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) hY),mul_comm]
    exact h₄
  rw [Affine.Point.some.injEq,hl]
  have hx : l^2 - 2*X = x := by unfold X; linear_combination h₁
  exact ⟨hx,by rw [hx]; unfold X Y; ring⟩

end SelmerRank.HigherRecord

