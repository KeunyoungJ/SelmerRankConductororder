import SelmerRank.HigherSwanCompleteGoals

/-! A square approximation to the splitting parameter that is too accurate
would produce an integral model with unit fourth invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
variable (W : WeierstrassCurve (LocalField v))

theorem potential_two_model (d t : F) (b : Fˣ) :
    let V : WeierstrassCurve F := ⟨0,d/4,0,-36*d^2*t,-d^3*t⟩
    let C : VariableChange F := ⟨b,0,b.val/2,0⟩
    C • V = ⟨1,(d-b.val^2)/(4*b.val^2),0,-36*(d/b.val^2)^2*t,-(d/b.val^2)^3*t⟩ := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  dsimp only
  ext1 <;> simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
    variableChange_a₆,Units.val_inv_eq_inv_val] <;> field_simp <;> ring

theorem potential_two_order (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ)) (ha : W.HasAdditiveReduction A) :
    w (-W.c₆/W.c₄) < 1 := by
  let := ha.toIsMinimal
  obtain ⟨n,h₄,_,hd,_⟩ := local_potential_orders v W hW h
  have h₀ : w W.c₄ < 1 := (localValuation_lt_one_iff v _).mpr ha.additiveReduction
  rw [h₄,←WithZero.exp_zero,WithZero.exp_lt_exp] at h₀
  rw [hd,←WithZero.exp_zero,WithZero.exp_lt_exp]
  omega


theorem potential_two_approx (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ))
    (ha : W.HasAdditiveReduction A) (b : F) :
    w (4*(-W.c₆/W.c₄)) < w (-W.c₆/W.c₄-b^2) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let d := -W.c₆/W.c₄
  obtain ⟨a,t,D,he,hd,ht,hu,hD⟩ := potential_three_model v W hW h
  rw [he] at hd hD
  have h₁ : w (4:F) < 1 := by
    have e : (4:LocalResidue v) = 0 := (CharP.cast_eq_zero_iff _ (residueCharacteristic v) 4).mpr (by rw [hv]; decide)
    have h₂ : (4:A) ∈ IsLocalRing.maximalIdeal A := by rw [←IsLocalRing.residue_eq_zero_iff,map_ofNat]; exact e
    have hh := (Valuation.mem_maximalIdeal_iff (v:=w)).mp h₂
    change w (algebraMap A F (4:A)) < 1 at hh
    rw [map_ofNat] at hh
    exact hh
  change w (4*d) < w (d-b^2)
  have h₀ : w (4*d) < w d := by rw [map_mul]; exact mul_lt_of_lt_one_left ((w).pos_iff.mpr hd) h₁
  by_contra hn
  have hb : w (b^2) = w d := by
    by_contra h'
    rcases lt_or_gt_of_ne h' with h' | h'
    · exact h₀.not_ge ((w).map_sub_eq_of_lt_left h' ▸ le_of_not_gt hn)
    · exact (h₀.trans h').not_ge ((w).map_sub_eq_of_lt_right h' ▸ le_of_not_gt hn)
  have hb' : b ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0),map_zero] at hb
    exact ((w).ne_zero_iff.mpr hd) hb.symm
  let u := Units.mk0 b hb'
  let C : VariableChange F := ⟨u,0,b/2,0⟩
  have hC : (C*D) • W = ⟨1,(d-b^2)/(4*b^2),0,-36*(d/b^2)^2*t,-(d/b^2)^3*t⟩ := by
    rw [mul_smul,hD]
    exact potential_two_model v d t u
  have hx : w (d/b^2) = 1 := by rw [map_div₀,hb,div_self ((w).ne_zero_iff.mpr hd)]
  have hi : ((C*D) • W).IsIntegral A := by
    rw [hC]
    apply local_integral_of_coefficients v
    refine ⟨by simp,?_,by simp,?_,?_⟩
    · rw [map_div₀,div_le_iff₀ ((w).pos_iff.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hb'))),one_mul,
        map_mul,hb,←map_mul]
      exact le_of_not_gt hn
    · rw [map_mul,map_mul,map_pow,hx,one_pow,mul_one]
      have h₃ : w (-36:F) ≤ 1 := by
        have e : w (algebraMap A F (-36:A)) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one _
        rw [map_neg,map_ofNat] at e
        exact e
      exact (mul_le_of_le_one_left zero_le h₃).trans ht.le
    · rw [map_mul,(w).map_neg,map_pow,hx,one_pow,one_mul]
      exact ht.le
  have he' := local_minimal_valuation v W hW ha.toIsMinimal _ hi
  have hb₀ : w b < 1 := by
    rw [map_pow] at hb
    by_contra hn'
    exact (potential_two_order v W hW h ha).not_ge (hb ▸ one_le_pow₀ (le_of_not_gt hn'))
  rw [variableChange_Δ,map_mul,map_pow,show (C*D).u = u by simp [C,VariableChange.mul_def,hu],
    Units.val_inv_eq_inv_val,map_inv₀,mul_le_iff_le_one_left ((w).pos_iff.mpr hW)] at he'
  exact (one_lt_pow₀ (one_lt_inv₀ ((w).pos_iff.mpr hb') |>.mpr hb₀) (by decide : 12 ≠ 0)).not_ge he'


theorem potential_two_scale (D u : F) (hu : u ≠ 0)
    (h : ∀ b : F, w (4*D) < w (D-b^2)) :
    ∀ b : F, w (4*(u^2*D)) < w (u^2*D-b^2) := by
  intro b
  rw [show 4*(u^2*D) = u^2*(4*D) by ring,
    show u^2*D-b^2 = u^2*(D-(b/u)^2) by field_simp,map_mul _ (u^2),map_mul _ (u^2)]
  exact mul_lt_mul_of_pos_left (h _) ((w).pos_iff.mpr (pow_ne_zero _ hu))

theorem potential_two_additive (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ))
    (ha : W.IsMinimal A) (he : ∀ b : F, w (4*(-W.c₆/W.c₄)) < w (-W.c₆/W.c₄-b^2)) :
    W.HasAdditiveReduction A := by
  let := ha
  obtain ⟨h₄,h₆,hv,hj⟩ := local_potential_invariants v W hW h
  have hi : w W.c₄ ≤ 1 := by
    rw [←integralModel_c₄_eq A W]
    exact (adicCompletionIntegers.integers K v).map_le_one _
  have hb : w W.Δ < 1 := hj.trans_le (pow_le_one₀ zero_le hi)
  refine ⟨(localValuation_lt_one_iff v _).mp hb,(localValuation_lt_one_iff v _).mp ?_⟩
  apply lt_of_le_of_ne hi
  intro hn
  have h₁ : w (-W.c₆/W.c₄) = 1 := by
    rw [map_div₀,(w).map_neg,hn,div_one]
    rw [hn,one_pow] at hv
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp hv
  let a := W.a₂*W.c₄-3*W.b₂*W.b₄+54*W.b₆
  have h₂ : w a ≤ 1 := by
    let V := W.integralModel A
    have e : a = algebraMap A F (V.a₂*V.c₄-3*V.b₂*V.b₄+54*V.b₆) := by
      simp only [V,map_add,map_mul,map_ofNat,map_sub,integralModel_a₂_eq,integralModel_c₄_eq,
        integralModel_b₂_eq,integralModel_b₄_eq,integralModel_b₆_eq]
      rfl
    rw [e]
    exact (adicCompletionIntegers.integers K v).map_le_one _
  have e : -W.c₆/W.c₄-W.a₁^2 = 4*a/W.c₄ := by
    rw [div_sub' h₄]
    congr 1
    unfold a
    unfold c₄ c₆ b₂ b₄ b₆
    ring
  have hf := he W.a₁
  rw [e,map_div₀,hn,div_one,map_mul,map_mul,h₁,mul_one] at hf
  exact hf.not_ge (mul_le_of_le_one_right zero_le h₂)

end SelmerRank.HigherRecord
