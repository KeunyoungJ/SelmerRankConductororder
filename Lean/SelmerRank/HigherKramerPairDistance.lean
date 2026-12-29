import SelmerRank.HigherKramerRamifiedSigns
import SelmerRank.HigherKramerPerturb

/-! With nonsquare derivative and nonsquare pair discriminant
the two quantities have equal order. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerPairTameChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_pair_distance (hv : (6:𝓞 K) ∉ v.asIdeal)
    (r A : F) (hD : ∀ z : F, z^2 ≠ -3*r^2-4*A)
    (hC : ∀ z : F, z^2 ≠ 3*r^2+A) :
    w (3*r^2+A) = w (-3*r^2-4*A) ∧ w r^2 ≤ w (-3*r^2-4*A) := by
  let C := 3*r^2+A
  let D := -3*r^2-4*A
  have h₄ := (localTame_constants v hv).2.1
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
  have h₁ : w r^2 ≤ w D := by
    by_contra! h
    obtain ⟨z,hz⟩ := kramer_square_perturb v hv (3*r/2) (D/4) (by
      rw [map_div₀,map_div₀,map_mul,h₃,one_mul,h₄,(localTame_constants v hv).1,div_one,div_one]
      exact h)
    exact hC z (by unfold D at hz; linear_combination hz)
  have h₂ : w r^2 ≤ w C := by
    by_contra! h
    obtain ⟨z,hz⟩ := kramer_square_perturb v hv (3*r) (4*C) (by
      rw [map_mul,map_mul,h₃,h₄,one_mul,one_mul]
      exact h)
    exact hD z (by unfold C at hz; linear_combination hz)
  refine ⟨le_antisymm ?_ ?_,h₁⟩
  · rw [show 3*r^2+A = ((3*r)^2-D)/4 by unfold D; ring,map_div₀,h₄,div_one]
    apply ((w).map_sub _ _).trans
    rw [map_pow,map_mul,h₃,one_mul]
    exact max_le h₁ le_rfl
  · rw [show -3*r^2-4*A = (3*r)^2-4*C by unfold C; ring]
    apply ((w).map_sub _ _).trans
    rw [map_pow,map_mul,map_mul,h₃,h₄,one_mul,one_mul]
    exact max_le h₂ le_rfl

end SelmerRank.HigherRecord

