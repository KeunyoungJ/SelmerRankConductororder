import SelmerRank.HigherShortIntegral

/-! Comparison of integral changes under perturbation of the two
short Weierstrass coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
variable (W V : WeierstrassCurve (LocalField v)) [W.IsShortNF] [V.IsShortNF] (C : VariableChange (LocalField v))

theorem local_short_integral_transfer (hW : W.IsIntegral A) (h : (C • W).IsIntegral A)
    (h₄ : w (V.a₄-W.a₄) < w W.Δ * w 12) (h₆ : w (V.a₆-W.a₆) < w W.Δ) :
    (C • V).IsIntegral A := by
  have hh := local_integral_coefficients v _ h
  have hg := local_short_scale v W C h hW
  have hs := local_short_translation v W C h
  have hu : 0 < w (C.u:F) := (w).pos_iff.mpr C.u.ne_zero
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h₁₂ : 0 < w (12:F) := (w).pos_iff.mpr (by norm_num)
  have hb : w (12:F) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one (12:A)
  have h₄' : w ((C.u⁻¹:F)^4 * (V.a₄-W.a₄)) ≤ w 12 := by
    rw [map_mul,map_pow,map_inv₀,inv_pow,inv_mul_le_iff₀ (pow_pos hu 4)]
    exact h₄.le.trans (mul_le_mul' hg.1 le_rfl)
  have h₆' : w ((C.u⁻¹:F)^6 * (V.a₆-W.a₆)) ≤ 1 := by
    rw [map_mul,map_pow,map_inv₀,inv_pow,inv_mul_le_iff₀ (pow_pos hu 6),mul_one]
    exact h₆.le.trans hg.2
  have hr : w (((C.u⁻¹:F)^2*C.r)*((C.u⁻¹:F)^4 * (V.a₄-W.a₄))) ≤ 1 := by
    rw [mul_assoc,map_mul] at hs
    rw [map_mul]
    exact (mul_le_mul' le_rfl h₄').trans (by rw [mul_comm]; exact hs)
  apply local_integral_of_coefficients
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [variableChange_a₁,W.a₁_of_isShortNF,V.a₁_of_isShortNF] using hh.1
  · simpa [variableChange_a₂,W.a₁_of_isShortNF,V.a₁_of_isShortNF,W.a₂_of_isShortNF,V.a₂_of_isShortNF] using hh.2.1
  · simpa [variableChange_a₃,W.a₁_of_isShortNF,V.a₁_of_isShortNF,W.a₃_of_isShortNF,V.a₃_of_isShortNF] using hh.2.2.1
  · have he : (C • V).a₄ = (C • W).a₄ + (C.u⁻¹:F)^4 * (V.a₄-W.a₄) := by
      simp only [variableChange_a₄,W.a₁_of_isShortNF,V.a₁_of_isShortNF,W.a₂_of_isShortNF,V.a₂_of_isShortNF,
        W.a₃_of_isShortNF,V.a₃_of_isShortNF,Units.val_inv_eq_inv_val]
      ring
    rw [he]
    exact ((w).map_add _ _).trans (max_le hh.2.2.2.1 (h₄'.trans hb))
  · have he : (C • V).a₆ = (C • W).a₆ + (C.u⁻¹:F)^6 * (V.a₆-W.a₆) +
        ((C.u⁻¹:F)^2*C.r)*((C.u⁻¹:F)^4 * (V.a₄-W.a₄)) := by
      simp only [variableChange_a₆,W.a₁_of_isShortNF,V.a₁_of_isShortNF,W.a₂_of_isShortNF,V.a₂_of_isShortNF,
        W.a₃_of_isShortNF,V.a₃_of_isShortNF,Units.val_inv_eq_inv_val]
      ring
    rw [he]
    exact ((w).map_add _ _).trans (max_le (((w).map_add _ _).trans
      (max_le hh.2.2.2.2 h₆')) hr)


omit [W.IsShortNF] [V.IsShortNF] in
theorem local_short_delta_compare (hΔ : w W.Δ = w V.Δ)
    (h : (C • W).IsIntegral A) (h' : (C • V).IsIntegral A) :
    valuation_Δ_aux A (C • W) = valuation_Δ_aux A (C • V) := by
  let := h
  let := h'
  apply Subtype.ext
  rw [valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral]
  rw [variableChange_Δ,variableChange_Δ,map_mul,map_mul]
  have he : (IsDiscreteValuationRing.maximalIdeal A).valuation F W.Δ =
      (IsDiscreteValuationRing.maximalIdeal A).valuation F V.Δ := by
    by_cases h₀ : W.Δ = 0
    · have hv : V.Δ = 0 := (w).zero_iff.mp (hΔ.symm.trans (by rw [h₀,map_zero]))
      rw [h₀,hv]
    have hn : V.Δ ≠ 0 := fun hx => h₀ ((w).zero_iff.mp (hΔ.trans (by rw [hx,map_zero])))
    let u := (IsDiscreteValuationRing.maximalIdeal A).valuation F
    have h₁ := (localValuation_eq_one_iff v (W.Δ/V.Δ)).mp (by
      rw [map_div₀,hΔ,div_self ((w).ne_zero_iff.mpr hn)])
    rw [map_div₀] at h₁
    exact (div_eq_one_iff_eq (u.ne_zero_iff.mpr hn)).mp h₁
  rw [he]

theorem local_short_minimal_transfer (hW : W.IsIntegral A) (hV : V.IsIntegral A)
    (hΔ : w W.Δ = w V.Δ)
    (h₄ : w (V.a₄-W.a₄) < w W.Δ * w 12) (h₆ : w (V.a₆-W.a₆) < w W.Δ)
    (h : (C • W).IsMinimal A) : (C • V).IsMinimal A := by
  let := h
  have hv := local_short_integral_transfer v W V C hW (inferInstance) h₄ h₆
  refine ⟨⟨by simpa using hv,fun D hD _ => ?_⟩⟩
  change valuation_Δ_aux A (D • C • V) ≤ valuation_Δ_aux A (1 • C • V)
  have hD' : ((D*C) • V).IsIntegral A := by rw [mul_smul]; exact hD
  have hw : ((D*C) • W).IsIntegral A := by
    apply local_short_integral_transfer v V W (D*C) hV hD'
    · rw [(w).map_sub_swap,hΔ] at h₄
      exact h₄
    · rw [(w).map_sub_swap,hΔ] at h₆
      exact h₆
  have h₁ := h.val_Δ_maximal.le (show (D • (C • W)).IsIntegral A by rw [←mul_smul]; exact hw)
  rw [one_smul,←mul_smul] at h₁
  rw [one_smul,←mul_smul,←local_short_delta_compare v W V C hΔ (inferInstance) hv,
    ←local_short_delta_compare v W V (D*C) hΔ hw hD']
  exact h₁


theorem local_short_c4_compare (hW : W.IsIntegral A) (h : (C • W).IsIntegral A)
    (h₄ : w (V.a₄-W.a₄) < w W.Δ * w 12) :
    w (C • W).c₄ = 1 ↔ w (C • V).c₄ = 1 := by
  have hg := (local_short_scale v W C h hW).1
  have hu : 0 < w (C.u:F) := (w).pos_iff.mpr C.u.ne_zero
  have h₁₂ : w (12:F) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one (12:A)
  have h₄₈ : w (48:F) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one (48:A)
  have he : w ((C • V).c₄ - (C • W).c₄) < 1 := by
    rw [variableChange_c₄,variableChange_c₄,c₄_of_isShortNF,c₄_of_isShortNF,←mul_sub,
      ←mul_sub,map_mul,map_pow,Units.val_inv_eq_inv_val,map_inv₀,inv_pow,map_mul,(w).map_neg,
      inv_mul_lt_iff₀ (pow_pos hu 4),mul_one]
    exact (mul_le_of_le_one_left zero_le h₄₈).trans_lt
      (h₄.trans_le ((mul_le_of_le_one_right zero_le h₁₂).trans hg))
  constructor
  · intro ha
    rw [show (C • V).c₄ = (C • W).c₄ + ((C • V).c₄-(C • W).c₄) by ring,
      (w).map_add_eq_of_lt_left (he.trans_eq ha.symm),ha]
  · intro ha
    rw [(w).map_sub_swap] at he
    rw [show (C • W).c₄ = (C • V).c₄ + ((C • W).c₄-(C • V).c₄) by ring,
      (w).map_add_eq_of_lt_left (he.trans_eq ha.symm),ha]

end SelmerRank.HigherRecord

