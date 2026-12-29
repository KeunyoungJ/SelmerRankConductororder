import SelmerRank.HigherKramerGood
import SelmerRank.LocalOrdersDensity

/-! The simple root has order one at additive reduction
when the pair discriminant is odd and the derivative is even. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v

theorem kramer_odd_center (hv : (6:𝓞 K) ∉ v.asIdeal) (p : A × A) (hp : localPrimitive v p)
    (r : F) (hr : r^3+(p.1:F)*r+(p.2:F) = 0) (h₁ : w r < 1)
    (hD : ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:F)))
    (hC : (2:ℤ) ∣ completionOrder v (3*r^2+(p.1:F))) : completionOrder v r = 1 := by
  let C := 3*r^2+(p.1:F)
  let D := -3*r^2-4*(p.1:F)
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
  have h₄ := (localTame_constants v hv).2.1
  have he : w (3*r)^2 = w C := by
    have hz : D = (3*r)^2 + -(4*C) := by unfold C D; ring
    have hh : w (-(4*C)) = w C := by rw [(w).map_neg,map_mul,h₄,one_mul]
    rcases lt_trichotomy (w (3*r)^2) (w C) with ht|ht|ht
    · have hu : w D = w C := by
        rw [hz,(w).map_add_eq_of_lt_right (by rw [map_pow,hh]; exact ht),hh]
      exact (hD (by change (2:ℤ) ∣ -(w D).log; rw [hu]; exact hC)).elim
    · exact ht
    · have hu : w D = w (3*r)^2 := by
        rw [hz,(w).map_add_eq_of_lt_left (by rw [map_pow,hh]; exact ht),map_pow]
      exact (hD (by change (2:ℤ) ∣ -(w D).log; rw [hu,WithZero.log_pow,nsmul_eq_mul]; omega)).elim
  rw [map_mul,h₃,one_mul] at he
  have hs : ¬ w r ≤ residueThreshold 2 := by
    intro hz
    have hh : w C ≤ residueThreshold 4 := by
      rw [←he,show residueThreshold 4 = residueThreshold 2 ^ 2 by rw [residueThreshold_pow]]
      exact pow_le_pow_left₀ zero_le hz _
    have hA : w (p.1:F) ≤ residueThreshold 4 := by
      rw [show (p.1:F) = C-3*r^2 by unfold C; ring]
      refine ((w).map_sub _ _).trans (max_le hh ?_)
      rw [map_mul,h₃,one_mul,map_pow,he]
      exact hh
    have hB : w (p.2:F) ≤ residueThreshold 6 := by
      rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr,(w).map_neg]
      apply ((w).map_add _ _).trans
      rw [map_pow,map_mul]
      refine max_le ?_ ?_
      · rw [show residueThreshold 6 = residueThreshold 2 ^ 3 by rw [residueThreshold_pow]]
        exact pow_le_pow_left₀ zero_le hz _
      · exact (mul_le_mul' hA hz).trans_eq (residueThreshold_mul 4 2)
    exact hp.elim (fun h => h hA) (fun h => h hB)
  have hn : r ≠ 0 := fun h => hs (by rw [h,map_zero]; exact zero_le)
  have ht := not_le.mp hs
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hn),residueThreshold,WithZero.exp_lt_exp] at ht
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hn),←WithZero.exp_zero,WithZero.exp_lt_exp] at h₁
  unfold completionOrder
  omega

end SelmerRank.HigherRecord

