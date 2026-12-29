import SelmerRank.HigherKramerGlobal
import SelmerRank.HigherHilbertIndex

/-! Every nonsplit parameter is a square multiple of the image
of a nonzero global element of order zero or one at the chosen place. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v

theorem kramer_small_parameter (d : Fˣ) :
    ∃ (a : Kˣ) (t : Fˣ), (ordPrime K v a = 0 ∨ ordPrime K v a = 1) ∧
      d = t^2 * finiteUnitsMap v a := by
  let π := globalUniformizer v
  have h₀ : ∃ (a : Kˣ) (t : Fˣ), d = t^2 * finiteUnitsMap v a := by
    by_cases h : (2:ℤ) ∣ (w d.val).log
    · have h₁ : ¬ (2:ℤ) ∣ (w (d * finiteUnitsMap v π).val).log := by
        rw [Units.val_mul,map_mul,WithZero.log_mul ((w).ne_zero_iff.mpr d.ne_zero)
          ((w).ne_zero_iff.mpr (finiteUnitsMap v π).ne_zero),
          show w (finiteUnitsMap v π).val = WithZero.exp (-1) by
            simpa [π] using hilbert_uniformizer_value v 1,WithZero.log_exp]
        omega
      obtain ⟨a,t,_,he⟩ := kramer_global_parameter v _ h₁
      refine ⟨a/π,t,?_⟩
      rw [map_div,←mul_div_assoc,←he,mul_div_cancel_right]
    · obtain ⟨a,t,_,he⟩ := kramer_global_parameter v d h
      exact ⟨a,t,he⟩
  obtain ⟨a,t,he⟩ := h₀
  let r := ordPrime K v a / 2
  refine ⟨a*(π^(-r))^2,t*(finiteUnitsMap v π)^r,?_,?_⟩
  · rw [ordPrime_mul,ordPrime_pow,ordPrime_zpow,show ordPrime K v π = 1 from globalUniformizer_order v]
    unfold r
    omega
  · rw [he,map_mul,map_pow,map_zpow,zpow_neg]
    rw [mul_pow,inv_pow,mul_mul_mul_comm (t^2),mul_inv_cancel,mul_one]

end SelmerRank.HigherRecord

