import SelmerRank.HigherSwanTame

/-! The tame conductor and discriminant bounds on minimal equations. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v

theorem local_small_order (x : F) (hx : w x < 1) :
    w x ≤ WithZero.exp (-1) := by
  by_cases h : w x = 0
  · rw [h]
    exact zero_le
  rw [← WithZero.exp_log h,WithZero.exp_le_exp]
  rw [← WithZero.exp_log h,←WithZero.exp_zero,WithZero.exp_lt_exp] at hx
  omega

theorem local_tame_constant (hv : 5 ≤ residueCharacteristic v) : w (1728:F) = 1 := by
  have hu := (tame_six_unit v hv).map (algebraMap A F)
  rw [map_ofNat] at hu
  have hx : w (6:F) ≤ 1 :=
    (adicCompletionIntegers.integers K v).map_le_one (6:A)
  have hy : w ((6:F)⁻¹) ≤ 1 := by
    obtain ⟨z,hz⟩ := tame_six_unit v hv
    have he := congrArg (algebraMap A F) hz
    rw [map_ofNat] at he
    rw [←he]
    have h := (adicCompletionIntegers.integers K v).map_le_one (z⁻¹:Aˣ).val
    rw [map_units_inv] at h
    exact h
  have h₁ : w (6:F) = 1 := le_antisymm hx ((inv_le_one₀ ((w).pos_iff.mpr hu.ne_zero)).mp
    (by rw [←map_inv₀]; exact hy))
  have h₂ : w (2:F) = 1 := by
    have h₃ : w (3:F) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one (3:A)
    rw [show (6:F) = 2*3 by norm_num,map_mul] at h₁
    exact le_antisymm ((adicCompletionIntegers.integers K v).map_le_one (2:A))
      (h₁.ge.trans (mul_le_of_le_one_right zero_le h₃))
  rw [show (1728:F) = 6^3*2^3 by norm_num,map_mul,map_pow,map_pow,h₁,h₂,one_pow,one_mul]

theorem local_additive_depth (hv : 5 ≤ residueCharacteristic v) (W : WeierstrassCurve F)
    (ha : W.HasAdditiveReduction A) (hW : W.Δ ≠ 0) :
    2 ≤ completionOrder v W.Δ := by
  have hd : w W.Δ < 1 := lt_of_le_of_ne ((localValuation_le_one_iff v _).mpr ha.badReduction.le)
    (fun he => ha.badReduction.ne ((localValuation_eq_one_iff v _).mp he))
  have hc : w W.c₄ < 1 := lt_of_le_of_ne ((localValuation_le_one_iff v _).mpr ha.additiveReduction.le)
    (fun he => ha.additiveReduction.ne ((localValuation_eq_one_iff v _).mp he))
  have h₆ : w W.c₆ ^ 2 < 1 := by
    rw [←map_pow,show W.c₆ ^ 2 = W.c₄ ^ 3 - 1728*W.Δ by rw [W.c_relation]; ring]
    apply lt_of_le_of_lt ((w).map_sub _ _)
    rw [map_pow,map_mul,local_tame_constant v hv,one_mul]
    exact max_lt (pow_lt_one₀ zero_le hc (by decide)) hd
  have hc₆ : w W.c₆ < 1 := lt_of_not_ge fun he => h₆.not_ge (one_le_pow₀ he)
  have hd' : w W.Δ ≤ WithZero.exp (-2) := by
    have hh := (w).map_sub (W.c₄^3) (W.c₆^2)
    rw [←W.c_relation,map_mul,local_tame_constant v hv,one_mul,map_pow,map_pow] at hh
    refine hh.trans (max_le ?_ ?_)
    · exact (pow_le_pow_left₀ zero_le (local_small_order v _ hc) _).trans (by
        rw [←WithZero.exp_nsmul,WithZero.exp_le_exp]; norm_num)
    · exact (pow_le_pow_left₀ zero_le (local_small_order v _ hc₆) _).trans (by
        rw [←WithZero.exp_nsmul,WithZero.exp_le_exp]; norm_num)
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hW),WithZero.exp_le_exp] at hd'
  unfold completionOrder
  omega


theorem local_bad_depth (W : WeierstrassCurve F) (hW : W.Δ ≠ 0)
    (hb : (IsDiscreteValuationRing.maximalIdeal A).valuation F W.Δ < 1) :
    1 ≤ completionOrder v W.Δ := by
  have he : w W.Δ < 1 := lt_of_le_of_ne ((localValuation_le_one_iff v _).mpr hb.le)
    (fun he => hb.ne ((localValuation_eq_one_iff v _).mp he))
  have hs := local_small_order v _ he
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hW),WithZero.exp_le_exp] at hs
  unfold completionOrder
  omega

theorem local_tame_bounds (hv : 5 ≤ residueCharacteristic v) (W : WeierstrassCurve F)
    (n : ℕ) (hn : HasLocalExponent v W n) (C : VariableChange F) (hc : (C • W).IsMinimal A) :
    n ≤ localConductorBound v ∧ (n : ℤ) ≤ completionOrder v (C • W).Δ := by
  have hΔ : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hn.1
  have h := hn.2 C hc
  let := hc
  have h₂ : 2 ≤ localConductorBound v := by unfold localConductorBound; omega
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (W := C • W) A with hg|hm|ha
  · rw [h.1 hg,Nat.cast_zero]
    have he := (localValuation_eq_one_iff v _).mpr hg.goodReduction
    unfold completionOrder
    rw [he,WithZero.log_one,neg_zero]
    exact ⟨Nat.zero_le _,le_rfl⟩
  · rw [h.2.1 hm,Nat.cast_one]
    exact ⟨by omega,local_bad_depth v _ hΔ hm.badReduction⟩
  · obtain ⟨s,hs,rfl⟩ := h.2.2 ha
    rw [IsLocalSwan.unique v hs (local_swan_tame v W hv hn.1),add_zero]
    exact ⟨h₂,by simpa using local_additive_depth v hv _ ha hΔ⟩

theorem local_tame_conductor (hv : 5 ≤ residueCharacteristic v) (W : WeierstrassCurve F)
    (n : ℕ) (hn : HasLocalExponent v W n) : n ≤ localConductorBound v := by
  obtain ⟨C,hc⟩ := W.exists_isMinimal A
  exact (local_tame_bounds v hv W n hn C hc).1

end SelmerRank.HigherRecord

