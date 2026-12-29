import SelmerRank.HigherKramerResidueSample

/-! The secant through two conjugate smooth points of the
nodal cubic gives an explicit trace abscissa. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace SelmerRank.HigherRecord

theorem kramer_residue_coordinate {F : Type} [Field F]
    (r b t s : F) (hb : 3*r+2*b = 0) (hne : t^2 ≠ s^2) :
    let x := r+t^2
    let z := r+s^2
    let y := t*(t^2-b)
    let u := s*(s^2-b)
    ((y-u)/(x-z))^2-x-z-r-b = (t^2-b)*(s^2-b)/(t+s)^2 := by
  dsimp
  have h₁ : t ≠ s := fun e => hne (congrArg (· ^ 2) e)
  have h₂ : t+s ≠ 0 := fun e => hne (by rw [show t = -s by linear_combination e,neg_sq])
  have h₃ : r+t^2-(r+s^2) ≠ 0 := by rw [add_sub_add_left_eq_sub]; exact sub_ne_zero.mpr hne
  rw [show (t*(t^2-b)-s*(s^2-b))/(r+t^2-(r+s^2)) = (t^2+t*s+s^2-b)/(t+s) by
    rw [div_eq_div_iff h₃ h₂]; ring]
  field_simp
  linear_combination -(t+s)^2*hb

end SelmerRank.HigherRecord

