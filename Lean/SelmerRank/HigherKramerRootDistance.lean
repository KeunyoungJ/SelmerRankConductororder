import SelmerRank.HigherKramerThreeRoots

/-! On a primitive additive short cubic with three rational roots
at a tame place, two distances to one root have order one. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v

theorem kramer_root_small (a b x : F) (ha : w a < 1) (hb : w b < 1)
    (hx : x^3+a*x+b = 0) : w x < 1 := by
  by_contra! h
  have h₁ : w (x^3) ≤ max (w (a*x)) (w b) := by
    rw [show x^3 = -(a*x+b) by linear_combination hx,(w).map_neg]
    exact (w).map_add _ _
  rw [map_pow,map_mul] at h₁
  have h₂ : w x ≤ w x^3 := by
    rw [show (3:ℕ) = 1+2 from rfl,pow_add,pow_one]
    exact le_mul_of_one_le_right zero_le (one_le_pow₀ h)
  have h₃ : w a * w x < w x := mul_lt_of_lt_one_left (zero_lt_one.trans_le h) ha
  exact (max_lt (h₃.trans_le h₂) (hb.trans_le (h.trans h₂))).not_ge h₁

theorem kramer_root_distance (p : A × A) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hp : localPrimitive v p) (ha : w (p.1:F) < 1) (hb : w (p.2:F) < 1)
    (x y z : F) (hx : x^3+(p.1:F)*x+(p.2:F) = 0)
    (hy : y^3+(p.1:F)*y+(p.2:F) = 0) (hz : z^3+(p.1:F)*z+(p.2:F) = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (completionOrder v (x-z) = 1 ∧ completionOrder v (y-z) = 1) ∨
    (completionOrder v (x-y) = 1 ∧ completionOrder v (z-y) = 1) ∨
    (completionOrder v (y-x) = 1 ∧ completionOrder v (z-x) = 1) := by
  have h₁ := kramer_root_small v _ _ x ha hb hx
  have h₂ := kramer_root_small v _ _ y ha hb hy
  have h₃ := kramer_root_small v _ _ z ha hb hz
  have h₀ (u t : F) (hu : w u < 1) (ht : w t < 1) (he : u ≠ t) :
      1 ≤ completionOrder v (u-t) := by
    have h := ((w).map_sub u t).trans_lt (max_lt hu ht)
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr (sub_ne_zero.mpr he)),←WithZero.exp_zero,WithZero.exp_lt_exp] at h
    unfold completionOrder
    omega
  have ha' := h₀ x y h₁ h₂ hxy
  have hb' := h₀ x z h₁ h₃ hxz
  have hc' := h₀ y z h₂ h₃ hyz
  have hm (u t : F) (he : u ≠ t) (h : 2 ≤ completionOrder v (u-t)) :
      w (u-t) ≤ residueThreshold 2 := by
    rw [residueThreshold,←WithZero.exp_log ((w).ne_zero_iff.mpr (sub_ne_zero.mpr he)),WithZero.exp_le_exp]
    unfold completionOrder at h
    omega
  have hs (u t : F) : completionOrder v (u-t) = completionOrder v (t-u) := by
    rw [completionOrder,completionOrder,show t-u = -(u-t) by ring,(w).map_neg]
  have hr : x+y+z = 0 := by
    have he (u t : F) (hu : u^3+(p.1:F)*u+(p.2:F) = 0)
        (ht : t^3+(p.1:F)*t+(p.2:F) = 0) (h : u ≠ t) : u^2+u*t+t^2+(p.1:F) = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      rw [mul_zero]
      linear_combination hu - ht
    exact (mul_eq_zero.mp (show (y-z)*(x+y+z) = 0 by
      linear_combination he x y hx hy hxy - he x z hx hz hxz)).resolve_left (sub_ne_zero.mpr hyz)
  have ht : ¬ (2 ≤ completionOrder v (x-y) ∧ 2 ≤ completionOrder v (x-z)) := by
    rintro ⟨hxy',hxz'⟩
    have h₄ := hm x y hxy hxy'
    have h₅ := hm x z hxz hxz'
    have hw : w x ≤ residueThreshold 2 := by
      have he := ((w).map_add (x-y) (x-z)).trans (max_le h₄ h₅)
      have h3 : w (3:F) = 1 := by
        rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
          (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
      rw [show x-y+(x-z) = 3*x by linear_combination -hr,map_mul,h3,one_mul] at he
      exact he
    have hw' : w y ≤ residueThreshold 2 := by
      have he := ((w).map_sub x (x-y)).trans (max_le hw h₄)
      simpa using he
    have he : (p.1:F) = -(x^2+x*y+y^2) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
      linear_combination hx - hy
    have hA : w (p.1:F) ≤ residueThreshold 4 := by
      rw [he,(w).map_neg]
      have h₆ : residueThreshold 2 * residueThreshold 2 = residueThreshold 4 := residueThreshold_mul _ _
      refine ((w).map_add _ _).trans (max_le (((w).map_add _ _).trans (max_le ?_ ?_)) ?_)
      · rw [map_pow,pow_two,←h₆]; exact mul_le_mul' hw hw
      · rw [map_mul,←h₆]; exact mul_le_mul' hw hw'
      · rw [map_pow,pow_two,←h₆]; exact mul_le_mul' hw' hw'
    have hB : w (p.2:F) ≤ residueThreshold 6 := by
      rw [show (p.2:F) = -(x^3+(p.1:F)*x) by linear_combination hx,(w).map_neg]
      refine ((w).map_add _ _).trans (max_le ?_ ?_)
      · rw [map_pow,show residueThreshold 6 = residueThreshold 2 ^ 3 by rw [residueThreshold_pow]]
        exact pow_le_pow_left₀ zero_le hw _
      · rw [map_mul,show residueThreshold 6 = residueThreshold 4 * residueThreshold 2 from
          (residueThreshold_mul 4 2).symm]
        exact mul_le_mul' hA hw
    exact hp.elim (fun h => h hA) (fun h => h hB)
  have hu : ¬ (2 ≤ completionOrder v (x-z) ∧ 2 ≤ completionOrder v (y-z)) := by
    rintro ⟨h,h'⟩
    refine ht ⟨?_,h⟩
    have he := ((w).map_sub (x-z) (y-z)).trans (max_le (hm x z hxz h) (hm y z hyz h'))
    rw [show x-z-(y-z) = x-y by ring,←WithZero.exp_log ((w).ne_zero_iff.mpr (sub_ne_zero.mpr hxy)),
      residueThreshold,WithZero.exp_le_exp] at he
    unfold completionOrder
    omega
  have hh : ¬ (2 ≤ completionOrder v (x-y) ∧ 2 ≤ completionOrder v (y-z)) := by
    rintro ⟨h,h'⟩
    refine ht ⟨h,?_⟩
    have he := ((w).map_add (x-y) (y-z)).trans (max_le (hm x y hxy h) (hm y z hyz h'))
    rw [show x-y+(y-z) = x-z by ring,←WithZero.exp_log ((w).ne_zero_iff.mpr (sub_ne_zero.mpr hxz)),
      residueThreshold,WithZero.exp_le_exp] at he
    unfold completionOrder
    omega
  rw [hs z y,hs y x,hs z x]
  omega

end SelmerRank.HigherRecord

