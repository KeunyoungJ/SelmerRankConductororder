import SelmerRank.HigherKramerPairOrder
import SelmerRank.HigherKramerOddCenter

/-! The separated root has order zero or one if its derivative
is square and the other pair does not split over the base field. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerIsolatedScaleChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_equal_order {hC : LocalConductorInput K} (p : LocalIntegers v × LocalIntegers v)
    (d : Kˣ) (r : F) (h : TameRamifiedDatum hC v p d r)
    (hD : ∀ z : F, z^2 ≠ -3*r^2-4*(p.1:F))
    (he : w (3*r^2+(p.1:F)) = w (-3*r^2-4*(p.1:F)))
    (h₁ : w r^2 ≤ w (-3*r^2-4*(p.1:F))) :
    completionOrder v (-3*r^2-4*(p.1:F)) = 1 ∨ completionOrder v (-3*r^2-4*(p.1:F)) = 3 := by
  let C := 3*r^2+(p.1:F)
  let D := -3*r^2-4*(p.1:F)
  have hv := kramer_tame_six v h.2.2.2.1
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
  have h₂ : w (p.1:F) ≤ w D := by
    rw [show (p.1:F) = C-3*r^2 by unfold C; ring]
    apply ((w).map_sub _ _).trans
    rw [map_mul,map_pow,h₃,one_mul]
    exact max_le he.le h₁
  have hr : r^3+(p.1:F)*r+(p.2:F) = 0 := h.2.2.2.2.2.1
  have h₄ : (localEquation v p).Δ = (4*C)^2*D := by
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    unfold C D
    ring
  have h₅ : w (localEquation v p).Δ = w D ^ 3 := by
    rw [h₄,map_mul,map_pow,map_mul,(localTame_constants v hv).2.1,one_mul,
      show w C = w D from he,←pow_succ]
  have hn : D ≠ 0 := fun e => hD 0 (by rw [zero_pow (by decide)]; exact e.symm)
  have hd : w D < 1 := by
    by_contra! e
    have h' := h.2.2.2.2.1
    have hf : localForm v p ≠ 0 := by
      intro hz
      apply h.1
      rw [localEquation_disc,localDiscriminant,hz,mul_zero]
      rfl
    have hu : localForm v p ∈ localResidueIdeal v 1 := by
      by_contra hz
      rw [localConductor_tame_primitive hC v p hv h.2.1 hf,ite_eq_right hz] at h'
      exact h' rfl
    have h₆ : w (localEquation v p).Δ < 1 := by
      rw [localEquation_disc,localDiscriminant,←ValuationSubring.coe_subtype,map_mul,map_neg,map_ofNat,map_mul]
      have hz : w (16:F) = 1 := by
        rw [show (16:F) = 4^2 by ring,map_pow,(localTame_constants v hv).2.1,one_pow]
      rw [(w).map_neg,hz,one_mul]
      rw [localResidueIdeal_one] at hu
      exact (Valuation.mem_maximalIdeal_iff (v:=w)).mp hu
    rw [h₅] at h₆
    exact h₆.not_ge (one_le_pow₀ e)
  have h₆ (n : ℕ) (hz : w D ≤ residueThreshold (2*n)) :
      p.1 ∈ localResidueIdeal v (2*n) ∧ p.2 ∈ localResidueIdeal v (3*n) := by
    have ha := h₂.trans hz
    have hu : w r ≤ residueThreshold n := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le
      rw [residueThreshold_pow]
      exact h₁.trans hz
    refine ⟨(mem_localResidueIdeal v _ _).mpr ha,(mem_localResidueIdeal v _ _).mpr ?_⟩
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr,(w).map_neg]
    apply ((w).map_add _ _).trans
    rw [map_pow,map_mul]
    refine max_le ?_ ?_
    · rw [←residueThreshold_pow]
      exact pow_le_pow_left₀ zero_le hu _
    · rw [show 3*n = 2*n+n by omega,←residueThreshold_mul]
      exact mul_le_mul' ha hu
  have h₇ : ¬ w D ≤ residueThreshold 4 := fun e =>
    h.2.1.elim (fun hz => hz (h₆ 2 e).1) (fun hz => hz (h₆ 2 e).2)
  have h₈ : w D ≠ residueThreshold 2 := fun e => h.2.2.2.2.2.2
    ⟨(h₆ 1 e.le).1,(h₆ 1 e.le).2,by rw [h₅,e,residueThreshold_pow]⟩
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hn),residueThreshold,WithZero.exp_le_exp] at h₇
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hn),residueThreshold,ne_eq,WithZero.exp_injective.eq_iff] at h₈
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hn),←WithZero.exp_zero,WithZero.exp_lt_exp] at hd
  change -(w D).log = 1 ∨ -(w D).log = 3
  omega

theorem kramer_isolated_scale {hC : LocalConductorInput K} (p : LocalIntegers v × LocalIntegers v)
    (d : Kˣ) (r : F) (h : TameRamifiedDatum hC v p d r)
    (hD : ∀ z : F, z^2 ≠ -3*r^2-4*(p.1:F))
    (hC' : ∃ z : F, z^2 = 3*r^2+(p.1:F)) :
    ∃ b : F, (b = 1 ∨ b = (finiteUnitsMap v d).val) ∧
      w r = w b ∧ w (-3*r^2-4*(p.1:F)) < w b^2 := by
  let C := 3*r^2+(p.1:F)
  let D := -3*r^2-4*(p.1:F)
  let a := finiteUnitsMap v d
  have hv := kramer_tame_six v h.2.2.2.1
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
  have h₄ := (localTame_constants v hv).2.1
  have h₁ : w r^2 ≤ w C := by
    by_contra! he
    obtain ⟨z,hz⟩ := kramer_square_perturb v hv (3*r) (4*C) (by
      rw [map_mul,map_mul,h₃,h₄,one_mul,one_mul]; exact he)
    exact hD z (by unfold C at hz; linear_combination hz)
  have h₂ : w D < w r^2 := by
    by_contra! he
    have hC₁ : w C = w D := by
      apply le_antisymm
      · rw [show C = ((3*r)^2-D)/4 by unfold C D; ring,map_div₀,h₄,div_one]
        apply ((w).map_sub _ _).trans
        rw [map_pow,map_mul,h₃,one_mul]
        exact max_le he le_rfl
      · rw [show D = (3*r)^2-4*C by unfold C D; ring]
        apply ((w).map_sub _ _).trans
        rw [map_pow,map_mul,map_mul,h₃,h₄,one_mul,one_mul]
        exact max_le h₁ le_rfl
    have ht := kramer_equal_order v p d r h hD hC₁ he
    obtain ⟨z,hz⟩ := hC'
    change z^2 = C at hz
    change completionOrder v D = 1 ∨ completionOrder v D = 3 at ht
    rw [completionOrder,←hC₁,←hz,map_pow,WithZero.log_pow,nsmul_eq_mul] at ht
    omega
  have hn : r ≠ 0 := fun e => h₂.not_ge (by rw [e,map_zero,zero_pow (by decide)]; exact zero_le)
  have hr' : r^3+(p.1:F)*r+(p.2:F) = 0 := h.2.2.2.2.2.1
  have h₅ : w r ≤ 1 := by
    by_contra! hz
    have h₆ : w (r^3) ≤ max (w ((p.1:F)*r)) (w (p.2:F)) := by
      rw [show r^3 = -((p.1:F)*r+(p.2:F)) by linear_combination hr',(w).map_neg]
      exact (w).map_add _ _
    rw [map_pow,map_mul] at h₆
    have h₇ : w r < w r^3 := by
      rw [show (3:ℕ) = 1+2 from rfl,pow_add,pow_one]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans hz) (one_lt_pow₀ hz (by decide))
    exact (max_lt ((mul_le_of_le_one_left zero_le p.1.property).trans_lt h₇)
      (p.2.property.trans_lt (hz.trans h₇))).not_ge h₆
  have h₆ : ¬ w r ≤ residueThreshold 2 := by
    intro hz
    have ha : w (p.1:F) ≤ residueThreshold 4 := by
      rw [show (p.1:F) = -(D+3*r^2)/4 by unfold D; ring,map_div₀,(w).map_neg,h₄,div_one]
      apply ((w).map_add _ _).trans
      rw [map_mul,map_pow,h₃,one_mul,show residueThreshold 4 = residueThreshold 2 ^ 2 by rw [residueThreshold_pow]]
      exact max_le (h₂.le.trans (pow_le_pow_left₀ zero_le hz _)) (pow_le_pow_left₀ zero_le hz _)
    have hb : w (p.2:F) ≤ residueThreshold 6 := by
      rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr',(w).map_neg]
      apply ((w).map_add _ _).trans
      rw [map_pow,map_mul]
      refine max_le ?_ ?_
      · rw [show residueThreshold 6 = residueThreshold 2 ^ 3 by rw [residueThreshold_pow]]
        exact pow_le_pow_left₀ zero_le hz _
      · rw [show residueThreshold 6 = residueThreshold 4 * residueThreshold 2 from (residueThreshold_mul 4 2).symm]
        exact mul_le_mul' ha hz
    exact h.2.1.elim (fun e => e ((mem_localResidueIdeal v _ _).mpr ha))
      (fun e => e ((mem_localResidueIdeal v _ _).mpr hb))
  have hw : w r = 1 ∨ w r = WithZero.exp (-1) := by
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hn),residueThreshold,WithZero.exp_le_exp] at h₆
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hn),←WithZero.exp_zero,WithZero.exp_le_exp] at h₅
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hn),←WithZero.exp_zero]
    exact (show (w r).log = 0 ∨ (w r).log = -1 by omega).imp (congrArg WithZero.exp) (congrArg WithZero.exp)
  rcases hw with hw|hw
  · exact ⟨1,Or.inl rfl,by rw [map_one]; exact hw,by rw [map_one,←hw]; exact h₂⟩
  have hu : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,h.2.2.1]
  exact ⟨a.val,Or.inr rfl,hw.trans hu.symm,by rw [hu,←hw]; exact h₂⟩

end SelmerRank.HigherRecord

