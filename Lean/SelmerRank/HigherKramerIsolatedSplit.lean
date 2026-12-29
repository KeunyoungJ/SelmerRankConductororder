import SelmerRank.HigherKramerIsolatedSign

/-! A rational split pair gives the unit sign test by separating
the square discriminant and the negative unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

theorem kramer_isolated_split (hL : TameIsolatedSign R) : TameRationalSplitSign R := by
  intro v p a r s t b hd hs ht hst h₁ h₂ h₃ hb
  let F := LocalField v
  let w := localValuation v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hb' : b ≠ 0 := hb.elim (fun e => e ▸ one_ne_zero) (fun e => e ▸ (finiteUnitsMap v a).ne_zero)
  have hrs : r ≠ s := sub_ne_zero.mp ((w).ne_zero_iff.mp (h₁.trans_ne ((w).ne_zero_iff.mpr hb')))
  have hrt : r ≠ t := sub_ne_zero.mp ((w).ne_zero_iff.mp (h₂.trans_ne ((w).ne_zero_iff.mpr hb')))
  have hr : r^3+(p.1:F)*r+(p.2:F) = 0 := hd.2.2.2.2.2.1
  change s^3+(p.1:F)*s+(p.2:F) = 0 at hs
  change t^3+(p.1:F)*t+(p.2:F) = 0 at ht
  have h₄ : r^2+r*s+s^2+(p.1:F) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
    rw [mul_zero]
    linear_combination hr-hs
  have h₅ : r^2+r*t+t^2+(p.1:F) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrt)
    rw [mul_zero]
    linear_combination hr-ht
  have hsum : r+s+t = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hst)
    rw [mul_zero]
    linear_combination h₄-h₅
  have hD : -3*r^2-4*(p.1:F) = (s-t)^2 := by linear_combination -4*h₄+(r+3*s-t)*hsum
  have h₆ : w r = w b := by
    have h₇ : w (3:F) = 1 := by
      rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
        (coeffOrder_two_three v (kramer_tame_six v hd.2.2.2.1)).2,neg_zero,WithZero.exp_zero]
    rw [←one_mul (w r),←h₇,←map_mul,show 3*r = (r-s)+(r-t) by linear_combination hsum]
    apply le_antisymm
    · exact ((w).map_add _ _).trans (max_le h₁.le h₂.le)
    · rw [show r-s+(r-t) = 2*(r-s)+(s-t) by ring,(w).map_add_eq_of_lt_left (by
        rw [map_mul,(localTame_constants v (kramer_tame_six v hd.2.2.2.1)).1,one_mul,h₁]
        exact h₃),map_mul,(localTame_constants v (kramer_tame_six v hd.2.2.2.1)).1,one_mul,h₁]
  have h₈ : w (-3*r^2-4*(p.1:F)) < w b^2 := by
    rw [hD,map_pow]
    exact pow_lt_pow_left₀ h₃ zero_le (by decide)
  let z := Units.mk0 (s-t) (sub_ne_zero.mpr hst)
  rw [kramer_isolated_disc v p a r hd (z^2) (by rw [hD]; rfl),hL v p a r b hd hb h₆ h₈,
    ←neg_one_mul (z^2),normBit_mul_square_right _ (hilbert_finite_index_dvd v a)]
  have hB := kramer_isolated_unit v (kramer_tame_six v hd.2.2.2.1) r b hb' h₆
  rw [kramer_unit_sign v (kramer_tame_six v hd.2.2.2.1) a hd.2.2.1 _ hB,neg_neg]

end SelmerRank.HigherRecord

