import SelmerRank.HigherKramerIsolatedSign

/-! A small close-pair discriminant forces negative j-order;
the splitting parameter differs by a square from minus six times the isolated root. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerPotentialRatioChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

theorem kramer_potential_ratio (hv : (6:𝓞 K) ∉ v.asIdeal)
    (x y r : F) (hr : r^3+x*r+y = 0) (hn : r ≠ 0) (hd : (localShort x y).Δ ≠ 0)
    (hs : w (-3*r^2-4*x) < w r ^ 2) :
    1 < w ((localShort x y).c₄^3/(localShort x y).Δ) ∧
      ∃ t : F, t ≠ 0 ∧ w t = 1 ∧ -(localShort x y).c₆/(localShort x y).c₄ = (-6*r)*t^2 := by
  let D := -3*r^2-4*x
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
  have h₄ : w (4:F) = 1 := (localTame_constants v hv).2.1
  have h₁ : w (3*r^2) = w r^2 := by rw [map_mul,h₃,one_mul,map_pow]
  have h₂ : w (3*r^2 + D) = w r^2 := by rw [(w).map_add_eq_of_lt_left (hs.trans_eq h₁.symm),h₁]
  have ha : w x = w r^2 := by
    rw [show x = -(3*r^2+D)/4 by unfold D; ring,map_div₀,(w).map_neg,h₂,h₄,div_one]
  have h₇ : w (3*r^2+x) = w r^2 := by
    rw [show 3*r^2+x = (9*r^2-D)/4 by unfold D; ring,map_div₀,h₄,div_one,
      (w).map_sub_eq_of_lt_left (show w D < w (9*r^2) by
        rw [show (9:F) = 3^2 by ring,map_mul,map_pow,map_pow,h₃,one_pow,one_mul]; exact hs),
      show (9:F) = 3^2 by ring,map_mul,map_pow,map_pow,h₃,one_pow,one_mul]
  have h₈ : w ((localShort x y).c₄) = w r^2 := by
    rw [show (localShort x y).c₄ = -(48:F)*x by simp [localShort,c₄,b₂,b₄]; ring,
      map_mul,(w).map_neg,show (48:F)=3*4^2 by ring,map_mul,map_pow,h₃,h₄,one_pow,one_mul,one_mul,ha]
  have h₉ : w ((localShort x y).Δ) = (w r^2)^2*w D := by
    rw [show (localShort x y).Δ = (4*(3*r^2+x))^2*D by
          simp [localShort,Δ,b₂,b₄,b₆,b₈,D]
          rw [show y = -(r^3+x*r) by linear_combination hr]
          ring,
      map_mul,map_pow,map_mul,h₄,one_mul,h₇]
  refine ⟨?_,?_⟩
  · rw [map_div₀,lt_div_iff₀ ((w).pos_iff.mpr hd),one_mul,map_pow,h₈,h₉,pow_succ (w r^2) 2]
    exact mul_lt_mul_of_pos_left hs (pow_pos (pow_pos ((w).pos_iff.mpr hn) 2) 2)
  have h₀ : w (D/r^2) < 1 := by
    rw [map_div₀,map_pow,div_lt_iff₀ (pow_pos ((w).pos_iff.mpr hn) _),one_mul]
    exact hs
  obtain ⟨hu,u,hu',hu₁⟩ := kramer_near_unit v hv 1 (-(D/r^2)) (map_one _) (by rw [(w).map_neg]; exact h₀)
  obtain ⟨hz,z,hz',hz₁⟩ := kramer_near_unit v hv 1 (D/(3*r^2)) (map_one _) (by
    rw [map_div₀,h₁,div_lt_iff₀ (pow_pos ((w).pos_iff.mpr hn) _),one_mul]; exact hs)
  have eu : w u = 1 := by
    rw [hu₁,map_mul,map_one,one_mul,map_pow] at hu
    exact (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp (hu.trans (one_pow _).symm)
  have ez : w z = 1 := by
    rw [hz₁,map_mul,map_one,one_mul,map_pow] at hz
    exact (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp (hz.trans (one_pow _).symm)
  refine ⟨u/z,div_ne_zero hu' hz',by rw [map_div₀,eu,ez,div_one],?_⟩
  have hA : x ≠ 0 := (w).ne_zero_iff.mp (ha.trans_ne (pow_ne_zero _ ((w).ne_zero_iff.mpr hn)))
  have hB : y = r*(D-r^2)/4 := by unfold D; linear_combination hr
  have hC : x = -(3*r^2+D)/4 := by unfold D; ring
  rw [one_mul] at hu₁ hz₁
  rw [show (localShort x y).c₆ = -(864:F)*y by simp [localShort,c₆,b₂,b₄,b₆]; ring,
    show (localShort x y).c₄ = -(48:F)*x by simp [localShort,c₄,b₂,b₄]; ring,
    div_pow,←hu₁,←hz₁,hB,hC]
  field_simp
  ring

end SelmerRank.HigherRecord

