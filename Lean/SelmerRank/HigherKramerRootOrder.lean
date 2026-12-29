import SelmerRank.HigherKramerAdditivePair

/-! When the other pair of roots has nonsquare discriminant
the rational root has maximal distance from that pair. -/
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

theorem kramer_isolated_order (hv : (6:𝓞 K) ∉ v.asIdeal) (p : A × A)
    (hp : localPrimitive v p) (r : F) (hr : r^3+(p.1:F)*r+(p.2:F) = 0)
    (h₁ : w r < 1) (ha : w (p.1:F) < 1)
    (hD : ∀ u : F, u^2 ≠ -3*r^2-4*(p.1:F)) :
    (completionOrder v (3*r^2+(p.1:F)) = 2) ∨
      (¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:F))) := by
  let C := 3*r^2+(p.1:F)
  let D := -3*r^2-4*(p.1:F)
  have hC : C ≠ 0 := by
    intro he
    apply hD (3*r)
    unfold C at he
    linear_combination 4*he
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
  have h₄ := (localTame_constants v hv).2.1
  have hh : w C < 1 := by
    apply ((w).map_add _ _).trans_lt
    rw [map_mul,h₃,one_mul,map_pow]
    exact max_lt (pow_lt_one₀ zero_le h₁ (by decide)) ha
  have hw : w (3*r)^2 ≤ w C := by
    by_contra! he
    have hr₀ : 3*r ≠ 0 := by intro hz; rw [hz,map_zero,zero_pow (by decide)] at he; exact he.not_ge zero_le
    have he' : w (D/(3*r)^2 - 1) < 1 := by
      rw [show D/(3*r)^2 - 1 = -(4*C)/(3*r)^2 by rw [div_sub_one (pow_ne_zero _ hr₀)]; congr 1; unfold C D; ring,
        map_div₀,(w).map_neg,map_mul,h₄,one_mul,map_pow,div_lt_iff₀
        (pow_pos ((w).pos_iff.mpr hr₀) 2),one_mul]
      exact he
    have hz : w (D/(3*r)^2 - 1) ≤ residueThreshold (2*localNatOrder v 2+1) := by
      rw [local_order_two_eq_zero v hv,show 2*0+1 = 1 by rfl]
      by_cases ht : D/(3*r)^2 - 1 = 0
      · rw [ht,map_zero]; exact zero_le
      rw [←WithZero.exp_log ((w).ne_zero_iff.mpr ht),residueThreshold,WithZero.exp_le_exp]
      rw [←WithZero.exp_log ((w).ne_zero_iff.mpr ht),←WithZero.exp_zero,WithZero.exp_lt_exp] at he'
      omega
    obtain ⟨u,hu⟩ := square_of_close_one v _ hz
    apply hD (u*(3*r))
    rw [mul_pow,hu,div_mul_cancel₀ _ (pow_ne_zero _ hr₀)]
  have hl : w C ≤ residueThreshold 4 → False := by
    intro he
    have hs : w r ≤ residueThreshold 2 := by
      rw [map_mul,h₃,one_mul] at hw
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le
      rw [residueThreshold_pow]
      exact hw.trans he
    have hA : w (p.1:F) ≤ residueThreshold 4 := by
      rw [show (p.1:F) = C-3*r^2 by unfold C; ring]
      refine ((w).map_sub _ _).trans (max_le he ?_)
      rw [map_mul,h₃,one_mul,map_pow,show residueThreshold 4 = residueThreshold 2 ^ 2 by rw [residueThreshold_pow]]
      exact pow_le_pow_left₀ zero_le hs 2
    have hB : w (p.2:F) ≤ residueThreshold 6 := by
      rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr,(w).map_neg]
      apply ((w).map_add _ _).trans
      rw [map_pow,map_mul]
      refine max_le ?_ ?_
      · rw [show residueThreshold 6 = residueThreshold 2 ^ 3 by rw [residueThreshold_pow]]
        exact pow_le_pow_left₀ zero_le hs _
      · exact (mul_le_mul' hA hs).trans_eq (residueThreshold_mul 4 2)
    exact hp.elim (fun h => h hA) (fun h => h hB)
  have he := not_le.mp hl
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hC),residueThreshold,WithZero.exp_lt_exp] at he
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hC),←WithZero.exp_zero,WithZero.exp_lt_exp] at hh
  change -(w C).log = 2 ∨ ¬ (2:ℤ) ∣ -(w D).log
  by_cases hc : -(w C).log = 2
  · exact Or.inl hc
  right
  have hlt : w (3*r)^2 < w C := by
    by_cases hz : 3*r = 0
    · rw [hz,map_zero,zero_pow (by decide)]; exact (w).pos_iff.mpr hC
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hz),←WithZero.exp_log ((w).ne_zero_iff.mpr hC),
      ←WithZero.exp_nsmul,WithZero.exp_lt_exp,nsmul_eq_mul]
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hz),←WithZero.exp_log ((w).ne_zero_iff.mpr hC),
      ←WithZero.exp_nsmul,WithZero.exp_le_exp,nsmul_eq_mul] at hw
    omega
  have hEq : w D = w C := by
    rw [show D = (3*r)^2 + -(4*C) by unfold C D; ring,(w).map_add_eq_of_lt_right (by
      rw [map_pow,(w).map_neg,map_mul w 4 C,h₄,one_mul]; exact hlt),
      (w).map_neg,map_mul,h₄,one_mul]
  rw [hEq]
  omega

end SelmerRank.HigherRecord

