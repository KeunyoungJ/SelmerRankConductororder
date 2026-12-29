import SelmerRank.ShortPointCoordinates

/-! Halving a rational two-torsion point forces a square
in the derivative and in one of the two tangent factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF]

theorem kramer_half_root (r : F) (hr : shortRhs W r = 0) (hr' : W.toAffine.Nonsingular r 0)
    (P : W.toAffine.Point) (h : 2 • P = .some r 0 hr') :
    ∃ u m : F, u ≠ 0 ∧ u^2 = 3*r^2 + W.a₄ ∧ m^2 = 3*r+2*u := by
  cases P with
  | zero =>
    change 2 • (0 : W.toAffine.Point) = _ at h
    rw [nsmul_zero] at h
    exact False.elim (Affine.Point.some_ne_zero _ h.symm)
  | some x y hxy =>
    have hy : y ≠ 0 := by
      intro e
      rw [two_nsmul,Affine.Point.add_self_of_Y_eq (by rw [shortPoint_negY,e,neg_zero])] at h
      exact Affine.Point.some_ne_zero _ h.symm
    obtain ⟨_,he⟩ := shortPoint_double_formula W x y hxy hy
    rw [he] at h
    let m := shortTangentNumerator W x / (2*y)
    have h₁ : m^2-2*x = r := (Affine.Point.some.inj h).1
    have h₂ : m*(x-(m^2-2*x))-y = 0 := (Affine.Point.some.inj h).2
    rw [h₁] at h₂
    have hu : x-r ≠ 0 := by intro e; rw [e,mul_zero,zero_sub,neg_eq_zero] at h₂; exact hy h₂
    refine ⟨x-r,m,hu,?_,by linear_combination h₁⟩
    have h₃ := shortPoint_equation W x y hxy
    unfold shortRhs at h₃ hr
    rw [show y = m*(x-r) by linear_combination -h₂] at h₃
    apply mul_left_cancel₀ hu
    linear_combination h₃ + hr - (x-r)^2*h₁

end SelmerRank.HigherRecord

