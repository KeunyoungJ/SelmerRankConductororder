import SelmerRank.HigherPotentialValuation
import SelmerRank.HigherRootModel

/-! Minimality bounds the common valuation parameter at a tame
place with negative j-order. -/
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
variable (W : WeierstrassCurve (LocalField v))

theorem local_minimal_valuation (hW : W.Δ ≠ 0) (h : W.IsMinimal A)
    (C : VariableChange F) (hC : (C • W).IsIntegral A) : w (C • W).Δ ≤ w W.Δ := by
  let := h
  let := hC
  have he := h.val_Δ_maximal.le hC
  rw [one_smul] at he
  have hh : (IsDiscreteValuationRing.maximalIdeal A).valuation F (C • W).Δ ≤
      (IsDiscreteValuationRing.maximalIdeal A).valuation F W.Δ := by
    have hd : (valuation_Δ_aux A (C • W)).val ≤ (valuation_Δ_aux A W).val := he
    rw [valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral] at hd
    exact hd
  let u := (IsDiscreteValuationRing.maximalIdeal A).valuation F
  have hp := (localValuation_le_one_iff v ((C • W).Δ / W.Δ)).mpr (by
    rw [map_div₀,div_le_iff₀ (u.pos_iff.mpr hW),one_mul]
    exact hh)
  rw [map_div₀,div_le_iff₀ ((w).pos_iff.mpr hW),one_mul] at hp
  exact hp

theorem local_tame_denominators (hv : 5 ≤ residueCharacteristic v) :
    w (-48:F) = 1 ∧ w (-864:F) = 1 := by
  have h := local_tame_constant v hv
  have h₀ (a b : A) (he : (a:F)*b = 1728) : w (a:F) = 1 := by
    have ha : w (a:F) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one a
    have hb : w (b:F) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one b
    rw [←he,map_mul] at h
    exact le_antisymm ha (h.ge.trans (mul_le_of_le_one_right zero_le hb))
  rw [(w).map_neg,(w).map_neg]
  exact ⟨h₀ 48 36 (by change (48:F)*36 = 1728; norm_num),h₀ 864 2 (by change (864:F)*2 = 1728; norm_num)⟩

theorem local_potential_minimal (hv : 5 ≤ residueCharacteristic v) (hW : W.Δ ≠ 0)
    (h : W.IsMinimal A) (n : ℤ) (h₄ : w W.c₄ = WithZero.exp (-2*n))
    (h₆ : w W.c₆ = WithZero.exp (-3*n)) : n = 0 ∨ n = 1 := by
  let := h
  have hi : w W.c₄ ≤ 1 := by
    rw [←integralModel_c₄_eq A W]
    exact (adicCompletionIntegers.integers K v).map_le_one _
  rw [h₄,←WithZero.exp_zero,WithZero.exp_le_exp] at hi
  by_contra hn
  have hn' : 2 ≤ n := by omega
  let u := Units.map (algebraMap K F).toMonoidHom (globalUniformizer v)
  have hu : w (u⁻¹:Fˣ).val = WithZero.exp 1 := by
    rw [Units.val_inv_eq_inv_val,map_inv₀,show w u.val = WithZero.exp (-1) from by
      simpa [u] using localValuation_uniformizer v 1,←WithZero.exp_neg]
    norm_num
  let D : VariableChange F := ⟨u,0,0,0⟩
  let C := D * W.toShortNF
  have hc : (C • W).IsIntegral A := by
    rw [show C • W = localScaledShort v W u by unfold C localScaledShort; rw [mul_smul]]
    let := local_scaled_short_spec v W u
    obtain ⟨ha,hb⟩ := local_scaled_short_coefficients v W u
    obtain ⟨h₁,h₂⟩ := local_tame_denominators v hv
    apply local_integral_of_coefficients v
    refine ⟨by simp,by simp,by simp,?_,?_⟩
    · rw [ha,map_div₀,map_mul,map_pow,h₁,div_one,hu,h₄,
        ←WithZero.exp_nsmul,←WithZero.exp_add,←WithZero.exp_zero,WithZero.exp_le_exp,nsmul_eq_mul]
      omega
    · rw [hb,map_div₀,map_mul,map_pow,h₂,div_one,hu,h₆,
        ←WithZero.exp_nsmul,←WithZero.exp_add,←WithZero.exp_zero,WithZero.exp_le_exp,nsmul_eq_mul]
      omega
  have hd := local_minimal_valuation v W hW h C hc
  have he : C.u = u := by simp [C,D,toShortNF,toCharNeTwoNF,VariableChange.mul_def]
  rw [variableChange_Δ,map_mul,map_pow,he,hu,mul_le_iff_le_one_left ((w).pos_iff.mpr hW),
    ←WithZero.exp_nsmul,←WithZero.exp_zero,WithZero.exp_le_exp] at hd
  norm_num at hd

end SelmerRank.HigherRecord

