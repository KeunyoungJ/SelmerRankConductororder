import SelmerRank.HigherKramerOddPerturb
import SelmerRank.HigherKramerOddUnits
import SelmerRank.HigherHilbertIndex

/-! A nonsquare unramified unit admits a norm representation
of itself with integral coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v

theorem kramer_odd_unit_pair (hv : (2:LocalResidue v) ≠ 0) (d : Kˣ)
    (he : ordPrime K v d = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val) :
    ∃ x y : F, w x ≤ 1 ∧ w y ≤ 1 ∧ x^2 - (finiteUnitsMap v d).val*y^2 = (finiteUnitsMap v d).val := by
  let a := finiteUnitsMap v d
  have hu : w a.val = 1 := by
    change w (algebraMap K F d.val) = 1
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
  obtain ⟨x,y,hxy⟩ := kramer_odd_unit_norm v hv a a hu hu
  change x^2-a.val*y^2 = a.val at hxy
  have h₁ : w y ≤ 1 := by
    by_contra! hy
    have hn : y ≠ 0 := by
      intro hz
      rw [hz,map_zero] at hy
      exact (zero_lt_one.trans hy).ne' rfl
    have h₂ : w (a.val/y^2) < w (x/y)^2 := by
      have ht : w (x^2) = w (a.val*y^2) := by
        rw [show x^2 = a.val+a.val*y^2 by linear_combination hxy,
          (w).map_add_eq_of_lt_right (by rw [map_mul,map_pow,hu,one_mul]; exact one_lt_pow₀ hy (by decide))]
      rw [map_div₀,map_pow,map_div₀,div_pow,hu,←map_pow (w) x,ht,map_mul,hu,one_mul,map_pow]
      exact div_lt_div_of_pos_right (one_lt_pow₀ hy (by decide)) (pow_pos (zero_lt_one.trans hy) _)
    obtain ⟨z,hz⟩ := kramer_odd_perturb v hv _ _ h₂
    apply h z
    rw [hz,div_pow]
    change _ = a.val
    field_simp
    linear_combination hxy
  have h₂ : w x ≤ 1 := by
    have ht : w (x^2) ≤ 1 := by
      rw [show x^2 = a.val+a.val*y^2 by linear_combination hxy]
      apply ((w).map_add _ _).trans
      rw [map_mul,map_pow,hu,one_mul]
      exact max_le le_rfl (pow_le_one₀ zero_le h₁)
    rw [map_pow] at ht
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le (ht.trans_eq (one_pow _).symm)
  exact ⟨x,y,h₂,h₁,hxy⟩

end SelmerRank.HigherRecord
