import SelmerRank.HigherPotentialThree
import SelmerRank.HigherKramerOddUnramifiedBit

/-! One rational root writes the discriminant as the pair discriminant
times a square, and determines the parity of the conductor at three. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerThreeDominanceChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_three_dominance (hC : LocalConductorInput K)
    (hv : residueCharacteristic v = 3)
    (p : LocalIntegers v × LocalIntegers v) (hd : (localEquation v p).Δ ≠ 0)
    (hf : localConductorExponent v hC (localEquation v p) = 1 ∨
      localConductorExponent v hC (localEquation v p) = 2)
    (r : F) (hr : r^3+(p.1:F)*r+(p.2:F) = 0)
    (ho : ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:F))) :
    let D := -3*r^2-4*(p.1:F)
    let C := 3*r^2+(p.1:F)
    (completionOrder v (localEquation v p).Δ : ZMod 2) = 1 ∧
      ((¬ (2:ℤ) ∣ completionOrder v C ∧ localConductorExponent v hC (localEquation v p) = 2) ∨
        (w D < w (3*r)^2 ∧
          (localConductorExponent v hC (localEquation v p) : ZMod 2) =
            1 + (completionOrder v (3*r) : ZMod 2))) := by
  intro D C
  let W := localEquation v p
  have h₄ := potential_three_four v hv
  have h₃ : w (3:F) ≤ 1 := by
    rw [←map_ofNat (algebraMap K F) 3]
    exact localValuation_algebraMap_le_one v _ (by
      have h := globalInteger_coeffOrder_nonneg v (3:𝓞 K)
      rw [map_ofNat] at h
      exact h)
  have hΔ : W.Δ = (4*C)^2*D := by
    rw [show W = localEquation v p from rfl,localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    unfold C D
    ring
  obtain ⟨hC₀,hD₀⟩ := mul_ne_zero_iff.mp (hΔ ▸ (show W.Δ ≠ 0 from hd))
  have hc : C ≠ 0 := fun e => hC₀ (by rw [e]; simp)
  have hΔ₁ : w W.Δ = (w C)^2*w D := by rw [hΔ,map_mul,map_pow,map_mul,h₄,one_mul]
  have hΔ₂ : (completionOrder v W.Δ : ZMod 2) = 1 := by
    rw [completionOrder,hΔ₁,WithZero.log_mul (pow_ne_zero _ ((w).ne_zero_iff.mpr hc))
      ((w).ne_zero_iff.mpr hD₀),WithZero.log_pow,nsmul_eq_mul]
    have hD : (-(w D).log : ℤ) % 2 = 1 := by
      change ¬ (2:ℤ) ∣ -(w D).log at ho
      omega
    rw [←Int.cast_one,ZMod.intCast_eq_intCast_iff']
    change _ % 2 = 1 % 2
    omega
  refine ⟨hΔ₂,?_⟩
  have h₁ : w W.c₄ = w (4*(3*r)^2+12*D) := by
    congr 1
    simp [W,localEquation,c₄,b₂,b₄,D]
    ring
  have h₂ : w (12:F) ≤ 1 := by rw [show (12:F)=4*3 by ring,map_mul,h₄,one_mul]; exact h₃
  have h₅ : w ((3*r)^2) ≠ w D := by
    intro e
    change ¬ (2:ℤ) ∣ -(w D).log at ho
    rw [←e,map_pow,WithZero.log_pow,nsmul_eq_mul] at ho
    omega
  have hu : w (4*C) = w C := by rw [map_mul,h₄,one_mul]
  have he : (3*r)^2 = D+4*C := by unfold D C; ring
  rcases lt_or_gt_of_ne h₅ with h|h
  · have hC' : w C = w D := by
      rw [←hu,show 4*C = (3*r)^2-D by rw [he]; ring,
        sub_eq_add_neg,(w).map_add_eq_of_lt_right (by rw [(w).map_neg]; exact h),(w).map_neg]
    have h₇ : w W.c₄ ≤ w D := by
      rw [h₁]
      apply ((w).map_add _ _).trans
      rw [map_mul,map_mul,h₄,one_mul]
      exact max_le h.le (mul_le_of_le_one_left zero_le h₂)
    left
    refine ⟨by unfold completionOrder; rw [hC']; exact ho,hf.resolve_left ?_⟩
    intro hf'
    have ht : 1 < w (W.c₄^3/W.Δ) := by
      obtain ⟨V,hm⟩ := W.exists_isMinimal (LocalIntegers v)
      let := hm
      have hg := (localConductorExponent_spec v hC W hd).1.2 V hm
      rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
        (W := V • W) (LocalIntegers v) with hGood|hMult|hAdd
      · exact (Nat.one_ne_zero (hf'.symm.trans (hg.1 hGood))).elim
      · have hne : (V • W).Δ ≠ 0 := by
          rw [variableChange_Δ]
          exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
        rw [←(local_potential_change v W V).1,map_div₀,map_pow,
          (localValuation_eq_one_iff v _).mpr hMult.multiplicativeReduction,one_pow,
          lt_div_iff₀ ((w).pos_iff.mpr hne),one_mul]
        exact (localValuation_lt_one_iff v _).mpr hMult.badReduction
      · obtain ⟨s,_,hs⟩ := hg.2.2 hAdd
        change localConductorExponent v hC W = 1 at hf'
        omega
    rw [map_div₀,map_pow,lt_div_iff₀ ((w).pos_iff.mpr hd),one_mul,hΔ₁,hC',←pow_succ] at ht
    exact ht.not_ge (pow_le_pow_left₀ zero_le h₇ _)
  have hC' : w C = w (3*r)^2 := by
    rw [←hu,show 4*C = (3*r)^2-D by rw [he]; ring,
      sub_eq_add_neg,(w).map_add_eq_of_lt_left (by rw [(w).map_neg]; exact h),map_pow]
  have h₇ : w W.c₄ = w (3*r)^2 := by
    rw [h₁,(w).map_add_eq_of_lt_left (by
      rw [map_mul,map_mul,h₄,one_mul]
      exact (mul_le_of_le_one_left zero_le h₂).trans_lt h),map_mul,h₄,one_mul,map_pow]
  have h₈ : 1 < w (W.c₄^3/W.Δ) := by
    rw [map_div₀,map_pow,lt_div_iff₀ ((w).pos_iff.mpr hd),one_mul,hΔ₁,hC',h₇,
      pow_succ (w (3*r)^2) 2]
    rw [map_pow] at h
    exact mul_lt_mul_of_pos_left h (pow_pos (zero_le.trans_lt h) _)
  right
  refine ⟨by rw [←map_pow]; exact h,?_⟩
  obtain ⟨V,hm⟩ := W.exists_isMinimal (LocalIntegers v)
  have hn : (V • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
  obtain ⟨n,_,hr',he'⟩ := potential_three_exponent v (V • W) hC hv hn
    (by rw [(local_potential_change v W V).1]; exact h₈) hm
  obtain ⟨m,h₄',_,h₆',_⟩ := local_potential_orders v W hd h₈
  have h₉ : m = completionOrder v (3*r) := by
    rw [h₇] at h₄'
    have hne : w (3*r) ≠ 0 := by
      intro e
      rw [e,zero_pow (by decide)] at h₄'
      exact WithZero.exp_ne_zero h₄'.symm
    rw [←WithZero.exp_log hne,
      ←WithZero.exp_nsmul,WithZero.exp_injective.eq_iff,nsmul_eq_mul] at h₄'
    unfold completionOrder
    omega
  rw [(local_potential_change v W V).2,map_mul,map_pow,h₆',
    ←WithZero.exp_log ((w).ne_zero_iff.mpr (Units.ne_zero _)),←WithZero.exp_nsmul,
    ←WithZero.exp_add,WithZero.exp_injective.eq_iff,nsmul_eq_mul] at hr'
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  rw [localConductorExponent_change v W V hC] at he'
  rw [←Int.cast_natCast,he',Int.cast_add,Int.cast_one]
  congr 1
  rw [ZMod.intCast_eq_intCast_iff']
  change n % 2 = completionOrder v (3*r) % 2
  omega

end SelmerRank.HigherRecord

