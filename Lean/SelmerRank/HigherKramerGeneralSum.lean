import SelmerRank.HigherKramerGeneralChord
import SelmerRank.HigherKramerChord

/-! Passing from the general chord identity to the group law. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] (W : WeierstrassCurve F) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)

include h₁ h₃ in
theorem kramer_general_chord_sum (h₂ : (2:F) ≠ 0) (x y z w u m : F)
    (hxy : W.toAffine.Nonsingular x y) (hzw : W.toAffine.Nonsingular z w)
    (ha : m^2 = x+z+W.a₂+u) (hb : w = m*(x-z)-y)
    (hc : 2*m*y-(3*x^2+2*W.a₂*x+W.a₄)+(x-z)*(x-u) = 0) :
    ∃ h : W.toAffine.Nonsingular u (m*(x-u)-y),
      (Affine.Point.some x y hxy) - (Affine.Point.some z w hzw) =
        Affine.Point.some u (m*(x-u)-y) h := by
  have he : W.toAffine.negY z w = -w := by simp [Affine.negY,h₁,h₃]
  have hn : W.toAffine.Nonsingular z (-w) := by
    rw [←he]
    exact (Affine.nonsingular_neg ..).mpr hzw
  have hne : ¬(x = z ∧ y = W.toAffine.negY z (-w)) := by
    rintro ⟨rfl,e⟩
    rw [sub_self,mul_zero,zero_sub] at hb
    have hz : y = 0 := by
      simp [Affine.negY,h₁,h₃,hb] at e
      exact (mul_eq_zero.mp (show 2*y = 0 by linear_combination e)).resolve_left h₂
    rw [Affine.nonsingular_iff'] at hxy
    apply hxy.2.elim
    · simp [hz] at hc
      simp [h₁,hz]
      linear_combination hc
    · simp [h₁,h₃,hz]
  have hs : W.toAffine.slope x z y (-w) = m := by
    by_cases e : x = z
    · subst z
      rw [sub_self,mul_zero,zero_sub] at hb
      have hy : y ≠ 0 := by
        intro t
        exact hne ⟨rfl,by simp [Affine.negY,h₁,h₃,hb,t]⟩
      rw [Affine.slope_of_Y_ne rfl (fun t => hne ⟨rfl,t⟩)]
      simp [Affine.negY,h₁,h₃]
      rw [show y+y=2*y by ring,div_eq_iff (mul_ne_zero h₂ hy)]
      linear_combination -hc
    rw [Affine.slope_of_X_ne e,div_eq_iff (sub_ne_zero.mpr e)]
    linear_combination hb
  have hx : W.toAffine.addX x z m = u := by
    simp [Affine.addX,h₁]
    linear_combination ha
  have hy : W.toAffine.addY x z y m = m*(x-u)-y := by
    rw [Affine.addY,Affine.negAddY,hx]
    simp [Affine.negY,h₁,h₃]
    ring
  have ht := Affine.nonsingular_add hxy hn hne
  rw [hs,hx,hy] at ht
  refine ⟨ht,?_⟩
  rw [sub_eq_add_neg]
  have hneg : -(Affine.Point.some z w hzw) = Affine.Point.some z (-w) hn := by
    rw [Affine.Point.neg_some]
    exact Affine.Point.some.injEq .. |>.mpr ⟨rfl,he⟩
  rw [hneg]
  by_cases e : x = z
  · rw [Affine.Point.add_of_Y_ne (fun a => hne ⟨e,a⟩)]
    exact Affine.Point.some.injEq .. |>.mpr ⟨hs ▸ hx,hs ▸ hy⟩
  rw [Affine.Point.add_of_X_ne e]
  apply Affine.Point.some.injEq .. |>.mpr
  rw [hs,hx,hy]
  exact ⟨rfl,rfl⟩

end SelmerRank.HigherRecord

