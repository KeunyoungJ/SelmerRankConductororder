import SelmerRank.HigherKramerOddTwo
import SelmerRank.HigherKramerUnramifiedNorm
import SelmerRank.HigherHilbertIndex

/-! At even common distance order, scaling the cubic around a rational root gives a good integral equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddEvenGoodChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_even_good (hC : LocalConductorInput K)
    (W : WeierstrassCurve F) [W.IsShortNF] (hW : W.Δ ≠ 0)
    (r : F) (hr : shortRhs W r = 0) (hv : (2:LocalResidue v) ≠ 0)
    (h₁ : w (3*r)^2 ≤ w (-3*r^2-4*W.a₄))
    (h₂ : w (3*r^2+W.a₄) = w (-3*r^2-4*W.a₄))
    (h₃ : (4:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄)) :
    localConductorExponent v hC W = 0 := by
  let D := -3*r^2-4*W.a₄
  let C := 3*r^2+W.a₄
  have hΔ : W.Δ = (4*C)^2*D := by
    simp [WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
    rw [show W.a₆ = -(r^3+W.a₄*r) by unfold shortRhs at hr; linear_combination hr]
    unfold D C
    ring
  have hD : D ≠ 0 := (mul_ne_zero_iff.mp (hΔ ▸ hW)).2
  obtain ⟨n,hn⟩ := h₃
  let u := (finiteUnitsMap v (globalUniformizer v))^n
  have hu : w u.val ^ 4 = w D := by
    unfold u
    rw [hilbert_uniformizer_value,←WithZero.exp_nsmul,nsmul_eq_mul,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr hD),WithZero.exp_injective.eq_iff]
    unfold completionOrder at hn
    unfold D
    omega
  let M : VariableChange F := ⟨u,r,0,0⟩
  let V := M • W
  have ha : V.IsIntegral (LocalIntegers v) := by
    apply local_integral_of_coefficients v
    refine ⟨by simp [V,M,variableChange_a₁],?_,by simp [V,M,variableChange_a₃],?_,?_⟩
    · simp [V,M,variableChange_a₂,map_mul,map_pow,map_inv₀]
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le
      rw [one_pow,mul_pow,inv_pow,←pow_mul,hu,inv_mul_le_iff₀ ((w).pos_iff.mpr hD),mul_one]
      simpa only [map_mul] using h₁
    · simp [V,M,variableChange_a₄,map_mul,map_pow,map_inv₀]
      rw [hu,show W.a₄+3*r^2 = C by unfold C; ring,h₂,inv_mul_cancel₀ ((w).ne_zero_iff.mpr hD)]
    · rw [show V.a₆ = 0 by
        simp [V,M,variableChange_a₆]
        unfold shortRhs at hr
        rw [show W.a₆ = -(r^3+W.a₄*r) by linear_combination hr]
        ring,map_zero]
      exact zero_le
  have hb : w V.Δ = 1 := by
    rw [show V = M • W from rfl,variableChange_Δ,hΔ,map_mul,map_pow,map_mul,map_pow,map_mul,
      kramer_odd_v4 v hv,one_mul,h₂,←hu,←pow_mul,show (4:ℕ)*2=8 by rfl,←pow_add]
    change w (u⁻¹:Fˣ).val ^ 12 * w u.val ^ 12 = 1
    rw [Units.val_inv_eq_inv_val,map_inv₀,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ ((w).ne_zero_iff.mpr u.ne_zero))]
  let := ha
  have hm : V.IsMinimal (LocalIntegers v) := by
    refine ⟨⟨by simpa only [one_smul] using ha,?_⟩⟩
    intro T ht _
    let := ht
    change (valuation_Δ_aux (LocalIntegers v) (T • V)).val ≤
      (valuation_Δ_aux (LocalIntegers v) (1 • V)).val
    rw [one_smul,valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral,
      (localValuation_eq_one_iff v _).mp hb]
    exact (localValuation_le_one_iff v _).mp (local_integral_discriminant v _ ht)
  exact (local_good_iff_zero v hC W hW M hm).mpr hb

end SelmerRank.HigherRecord
