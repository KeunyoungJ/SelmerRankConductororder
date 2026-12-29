import SelmerRank.LocalDensityStability
import SelmerRank.ConductorInvariance

/-! Uniform control of the translated coefficients of a short integral
Weierstrass equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
variable (W : WeierstrassCurve (LocalField v)) (C : VariableChange (LocalField v))

theorem local_integral_coefficients (h : W.IsIntegral A) :
    w W.a₁ ≤ 1 ∧ w W.a₂ ≤ 1 ∧ w W.a₃ ≤ 1 ∧ w W.a₄ ≤ 1 ∧ w W.a₆ ≤ 1 := by
  let := h
  have h₀ (x : A) : w (algebraMap A F x) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one x
  exact ⟨(integralModel_a₁_eq A W) ▸ h₀ _,(integralModel_a₂_eq A W) ▸ h₀ _,
    (integralModel_a₃_eq A W) ▸ h₀ _,(integralModel_a₄_eq A W) ▸ h₀ _,
    (integralModel_a₆_eq A W) ▸ h₀ _⟩

theorem local_integral_of_coefficients
    (h : w W.a₁ ≤ 1 ∧ w W.a₂ ≤ 1 ∧ w W.a₃ ≤ 1 ∧ w W.a₄ ≤ 1 ∧ w W.a₆ ≤ 1) :
    W.IsIntegral A := by
  let h₀ := fun x => (adicCompletionIntegers.integers K v).exists_of_le_one (r:=x)
  exact isIntegral_of_exists_lift A (h₀ _ h.1) (h₀ _ h.2.1) (h₀ _ h.2.2.1)
    (h₀ _ h.2.2.2.1) (h₀ _ h.2.2.2.2)

theorem local_integral_discriminant (h : W.IsIntegral A) : w W.Δ ≤ 1 := by
  let := h
  obtain ⟨x,hx⟩ := Δ_integral_of_isIntegral A W
  rw [←hx]
  exact (adicCompletionIntegers.integers K v).map_le_one x

theorem local_short_translation [W.IsShortNF] (h : (C • W).IsIntegral A) :
    w (12 * (C.u⁻¹:F)^2 * C.r) ≤ 1 := by
  have h₁ := local_integral_coefficients v _ h
  have hc : 12 * (C.u⁻¹:F)^2 * C.r = 4*(C • W).a₂ + (C • W).a₁^2 := by
    rw [variableChange_a₁,variableChange_a₂]
    simp only [a₁_of_isShortNF,a₂_of_isShortNF,Units.val_inv_eq_inv_val]
    ring
  have h₄ : w (4:F) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one (4:A)
  rw [hc]
  apply ((w).map_add _ _).trans
  rw [map_mul,map_pow]
  exact max_le ((mul_le_of_le_one_right zero_le h₁.2.1).trans h₄) (pow_le_one₀ zero_le h₁.1)

theorem local_short_scale (h : (C • W).IsIntegral A) (hW : W.IsIntegral A) :
    w W.Δ ≤ w (C.u:F)^4 ∧ w W.Δ ≤ w (C.u:F)^6 := by
  have h₁ := local_integral_discriminant v _ h
  rw [variableChange_Δ,map_mul,map_pow,Units.val_inv_eq_inv_val,map_inv₀] at h₁
  have hu : 0 < w (C.u:F) := (w).pos_iff.mpr C.u.ne_zero
  rw [inv_pow,inv_mul_le_iff₀ (pow_pos hu 12),mul_one] at h₁
  by_cases he : w (C.u:F) ≤ 1
  · exact ⟨h₁.trans (pow_le_pow_of_le_one zero_le he (by decide)),h₁.trans (pow_le_pow_of_le_one zero_le he (by decide))⟩
  · exact ⟨(local_integral_discriminant v _ hW).trans (one_le_pow₀ (le_of_not_ge he)),
      (local_integral_discriminant v _ hW).trans (one_le_pow₀ (le_of_not_ge he))⟩

end SelmerRank.HigherRecord

