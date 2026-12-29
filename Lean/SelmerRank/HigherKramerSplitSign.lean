import SelmerRank.HigherKramerRationalSign

/-! The separated split pair is the unscaled instance of the
general rational split sign comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

theorem kramer_split_sign_of_rational (hL : TameRationalSplitSign R) :
    TameSplitSign R := by
  intro v p a r hd hC' hD ht
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  let w := localValuation v
  have hv := kramer_tame_six v hd.2.2.2.1
  obtain ⟨t,ht⟩ := ht
  let s := (-r+t)/2
  let u := (-r-t)/2
  have hr : r^3+(p.1:F)*r+(p.2:F) = 0 := hd.2.2.2.2.2.1
  have hs : shortRhs (localEquation v p) s = 0 := by
    change s^3+(p.1:F)*s+(p.2:F) = 0
    unfold s
    linear_combination hr + (t-3*r)/8*ht
  have hu : shortRhs (localEquation v p) u = 0 := by
    change u^3+(p.1:F)*u+(p.2:F) = 0
    unfold u
    linear_combination hr + (-t-3*r)/8*ht
  have he : w t < 1 := by
    by_contra! hz
    rw [←ht,map_pow] at hD
    exact hD.not_ge (one_le_pow₀ hz)
  have h₄ : w (s-u) < 1 := by rw [show s-u = t by unfold s u; ring]; exact he
  have hf : s ≠ u := by
    intro e
    have hz : t = 0 := by unfold s u at e; linear_combination e
    apply hd.1
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = 0
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    rw [hz,zero_pow (by decide)] at ht
    linear_combination -16*(3*r^2+(p.1:F))^2*ht
  have hb : w (3*r/2) = 1 := by
    have hh : w ((3*r)^2) = 1 := by
      rw [show (3*r)^2 = (-3*r^2-4*(p.1:F))+4*(3*r^2+(p.1:F)) by ring,
        (w).map_add_eq_of_lt_right (by rw [map_mul,(localTame_constants v hv).2.1,hC',one_mul]; exact hD),
        map_mul,(localTame_constants v hv).2.1,hC',one_mul]
    rw [map_pow] at hh
    rw [map_div₀,(localTame_constants v hv).1,div_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : (2:ℕ) ≠ 0)).mp hh
  have h₁ : w (r-s) = 1 := by
    rw [show r-s = 3*r/2+ -(t/2) by unfold s; ring,(w).map_add_eq_of_lt_left
      (by rw [(w).map_neg,map_div₀,(localTame_constants v hv).1,div_one,hb]; exact he),hb]
  have h₂ : w (r-u) = 1 := by
    rw [show r-u = 3*r/2+t/2 by unfold u; ring,(w).map_add_eq_of_lt_left
      (by rw [map_div₀,(localTame_constants v hv).1,div_one,hb]; exact he),hb]
  have h₃ := hL v p a r s u 1 hd hs hu hf (by rw [map_one]; exact h₁)
    (by rw [map_one]; exact h₂) (by rw [map_one]; exact h₄) (Or.inl rfl)
  rw [div_one] at h₃
  exact h₃

end SelmerRank.HigherRecord

