import SelmerRank.QuarticLocalPlaceWeight
import SelmerRank.QuarticPrecision
import SelmerRank.QuarticRootFieldRamification

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quarticPlaceOrder_threshold (x : LocalField v) (n : ℤ) :
    localValuation v x≤WithZero.exp (-n) ↔ x=0∨n≤quarticPlaceOrder v x := by
  by_cases hx : x=0
  · simp [hx]
  · rw [or_iff_right hx,quarticPlaceOrder,ite_eq_right hx]
    nth_rw 1 [←WithZero.exp_log ((localValuation v).ne_zero_iff.mpr hx)]
    rw [WithZero.exp_le_exp]
    omega

theorem quarticPlaceContent_thresholds (c : ℤ) (hc : 0≤c)
    (f : BinaryQuartic (LocalField v)) (hd : f.discInvariant≠0) :
    (localValuation v f.normalizedA≤1 ∧ localValuation v f.normalizedB≤1 ∧ quarticPlaceContent v f=c) ↔
      localValuation v f.normalizedA≤WithZero.exp (-(4*c)) ∧
      localValuation v f.normalizedB≤WithZero.exp (-(6*c)) ∧
      ¬(localValuation v f.normalizedA≤WithZero.exp (-(4*(c+1))) ∧
        localValuation v f.normalizedB≤WithZero.exp (-(6*(c+1)))) := by
  have hAB : f.normalizedA≠0∨f.normalizedB≠0 := by
    by_contra! h
    have ha : f.I=0 := by
      have he := (div_eq_zero_iff.mp h.1).resolve_right (by
        exact fun hz=>localNatCast_ne_zero v (by decide : (48:ℕ)≠0) (Subtype.ext hz))
      exact neg_eq_zero.mp he
    have hb : f.J=0 := by
      have he := (div_eq_zero_iff.mp h.2).resolve_right (by
        exact fun hz=>localNatCast_ne_zero v (by decide : (1728:ℕ)≠0) (Subtype.ext hz))
      exact neg_eq_zero.mp he
    exact hd (by simp [BinaryQuartic.discInvariant,ha,hb])
  rw [←WithZero.exp_zero,show (0:ℤ)= -0 by rfl]
  simp only [quarticPlaceOrder_threshold,quarticPlaceContent]
  by_cases ha : f.normalizedA=0 <;> by_cases hb : f.normalizedB=0 <;>
    simp [ha,hb] at * <;> omega


end SelmerRank
