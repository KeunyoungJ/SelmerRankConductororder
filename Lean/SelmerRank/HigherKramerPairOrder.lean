import SelmerRank.HigherKramerPairDistance

/-! The nonsquare pair of local invariants has common order one
or three on the primitive tame bad locus away from twisted good reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerPairOrderChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_pair_order {hC : LocalConductorInput K} (p : LocalIntegers v × LocalIntegers v)
    (d : Kˣ) (r : F) (h : TameRamifiedDatum hC v p d r)
    (hD : ∀ z : F, z^2 ≠ -3*r^2-4*(p.1:F))
    (hC' : ∀ z : F, z^2 ≠ 3*r^2+(p.1:F)) :
    completionOrder v (-3*r^2-4*(p.1:F)) = 1 ∨ completionOrder v (-3*r^2-4*(p.1:F)) = 3 := by
  let C := 3*r^2+(p.1:F)
  let D := -3*r^2-4*(p.1:F)
  have hv := kramer_tame_six v h.2.2.2.1
  obtain ⟨he,h₁⟩ := kramer_pair_distance v hv r (p.1:F) hD hC'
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

end SelmerRank.HigherRecord

