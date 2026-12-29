import SelmerRank.HigherSwanBound

/-! Additive reduction has discriminant depth at least two, including in
residue characteristics two and three. -/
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
local notation "M" => IsLocalRing.maximalIdeal A
local notation "φ" => IsLocalRing.residue A

theorem local_square_depth (a : A) (ha : a ∈ (M)^2) :
    w (algebraMap A F a) ≤ WithZero.exp (-2) := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro x hx y hy
    have h₁ : w (algebraMap A F x) ≤ WithZero.exp (-1) :=
      local_small_order v _ ((Valuation.mem_maximalIdeal_iff (v:=w)).mp hx)
    have h₂ : w (algebraMap A F y) ≤ WithZero.exp (-1) :=
      local_small_order v _ ((Valuation.mem_maximalIdeal_iff (v:=w)).mp hy)
    rw [map_mul,map_mul]
    refine (mul_le_mul' h₁ h₂).trans ?_
    rw [←WithZero.exp_add,WithZero.exp_le_exp]
    norm_num
  · intro x y hx hy
    rw [map_add]
    exact ((w).map_add _ _).trans (max_le hx hy)

theorem local_wild_integral_depth (W : WeierstrassCurve A) (hd : W.Δ ∈ M)
    (hc : W.c₄ ∈ M) (hv : residueCharacteristic v < 5) : W.Δ ∈ (M)^2 := by
  have hp := residueCharacteristic_prime v
  have h : residueCharacteristic v = 2 ∨ residueCharacteristic v = 3 := by
    interval_cases ht : residueCharacteristic v <;> simp_all <;> norm_num at hp
  have hu (a : A) : a ∈ M ↔ φ a = 0 := (IsLocalRing.residue_eq_zero_iff _).symm
  have hg := (hu _).mp hd
  have hc' := (hu _).mp hc
  let E := W.map φ
  have hΔ : E.Δ = 0 := (map_Δ _ _).trans hg
  have h₄ : E.c₄ = 0 := (map_c₄ _ _).trans hc'
  have hb₂ : W.b₂ ∈ M := by
    apply (hu _).mpr
    rw [←map_b₂]
    change E.b₂ = 0
    have h₂ : (24:LocalResidue v) = 0 := (CharP.cast_eq_zero_iff _ (residueCharacteristic v) 24).mpr
      (h.elim (fun he => he ▸ by decide) (fun he => he ▸ by decide))
    rw [c₄,h₂,zero_mul,sub_zero] at h₄
    exact eq_zero_of_pow_eq_zero h₄
  have ha : W.b₄ ∈ M ∧ (W.b₆ ∈ M ∨ (3:A) ∈ M) := by
    rcases h with h|h
    · let : CharP (LocalResidue v) 2 := h ▸ inferInstanceAs (CharP (LocalResidue v) (residueCharacteristic v))
      have hx : E.a₁ = 0 := by
        have he := (hu _).mp hb₂
        rw [←map_b₂] at he
        change E.b₂ = 0 at he
        rw [b₂_of_char_two] at he
        exact eq_zero_of_pow_eq_zero he
      rw [Δ_of_char_two,hx] at hΔ
      have hy : E.a₃ = 0 := eq_zero_of_pow_eq_zero (by simpa using hΔ : E.a₃^4 = 0)
      refine ⟨(hu _).mpr ?_,Or.inl ((hu _).mpr ?_)⟩
      · rw [←map_b₄]
        change E.b₄ = 0
        rw [b₄_of_char_two,hx,zero_mul]
      · rw [←map_b₆]
        change E.b₆ = 0
        rw [b₆_of_char_two,hy,zero_pow (by decide)]
    · let : CharP (LocalResidue v) 3 := h ▸ inferInstanceAs (CharP (LocalResidue v) (residueCharacteristic v))
      have he := (hu _).mp hb₂
      rw [←map_b₂] at he
      change E.b₂ = 0 at he
      rw [Δ_of_char_three,he,zero_pow (by decide),neg_zero,zero_mul,zero_sub] at hΔ
      have hn : (8:LocalResidue v) ≠ 0 := mt ((CharP.cast_eq_zero_iff _ 3 8).mp) (by decide)
      refine ⟨(hu _).mpr ?_,Or.inr ((hu _).mpr ?_)⟩
      · rw [←map_b₄]
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (neg_eq_zero.mp hΔ)).resolve_left hn)
      · rw [map_ofNat]
        exact (CharP.cast_eq_zero_iff _ 3 3).mpr dvd_rfl
  have hp₂ : W.b₂^2 ∈ (M)^2 := Ideal.pow_mem_pow hb₂ 2
  have hp₄ : W.b₄^3 ∈ (M)^2 := Ideal.pow_le_pow_right (by decide : 2 ≤ 3) (Ideal.pow_mem_pow ha.1 3)
  have hp₆ : (27:A)*W.b₆^2 ∈ (M)^2 := by
    rcases ha.2 with h₆|h₃
    · exact ((M)^2).mul_mem_left _ (Ideal.pow_mem_pow h₆ 2)
    rw [show (27:A) = 3^3 by norm_num]
    exact ((M)^2).mul_mem_right _ (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) (Ideal.pow_mem_pow h₃ 3))
  have hp₂₄ : W.b₂*W.b₄ ∈ (M)^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hb₂ ha.1
  rw [Δ,neg_mul]
  refine ((M)^2).add_mem (((M)^2).sub_mem (((M)^2).sub_mem ?_ ?_) hp₆) ?_
  · exact ((M)^2).neg_mem (((M)^2).mul_mem_right _ hp₂)
  · exact ((M)^2).mul_mem_left _ hp₄
  · rw [mul_assoc (9:A)]
    exact ((M)^2).mul_mem_right _ (((M)^2).mul_mem_left _ hp₂₄)


theorem local_wild_depth (hv : residueCharacteristic v < 5) (W : WeierstrassCurve F)
    (ha : W.HasAdditiveReduction A) (hW : W.Δ ≠ 0) :
    2 ≤ completionOrder v W.Δ := by
  let := ha.toIsMinimal
  let E := integralModel A W
  have hd : E.Δ ∈ M := by
    apply (valuation_lt_one_iff_mem (K:=LocalField v) (IsDiscreteValuationRing.maximalIdeal A) E.Δ).mp
    change (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap A F (integralModel A W).Δ) < 1
    rw [integralModel_Δ_eq A W]
    exact ha.badReduction
  have hc : E.c₄ ∈ M := by
    apply (valuation_lt_one_iff_mem (K:=LocalField v) (IsDiscreteValuationRing.maximalIdeal A) E.c₄).mp
    change (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap A F (integralModel A W).c₄) < 1
    rw [integralModel_c₄_eq A W]
    exact ha.additiveReduction
  have hs := local_square_depth v E.Δ (local_wild_integral_depth v E hd hc hv)
  unfold E at hs
  rw [integralModel_Δ_eq A W,←WithZero.exp_log ((w).ne_zero_iff.mpr hW),WithZero.exp_le_exp] at hs
  unfold completionOrder
  omega

end SelmerRank.HigherRecord

