import SelmerRank.HigherKramerPerturb
import SelmerRank.LocalOrdersDensity
import SelmerRank.LocalSwan

/-! The cubic quadratic factor is a nonzero square at a
rational abscissa supporting a point after an unramified extension
when the pair discriminant has odd order. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerFactorsChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_tangent_factors (hv : (6:𝓞 K) ∉ v.asIdeal)
    (r a x : F) (hc : w (3*r^2+a) = 1) (hd : w (-3*r^2-4*a) < 1)
    (ho : ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*a))
    (hx : (2:ℤ) ∣ completionOrder v ((x-r)*(x^2+x*r+r^2+a))) :
    ∃ t : F, t ≠ 0 ∧ t^2 = x^2+x*r+r^2+a ∧
      2*x+r+2*t ≠ 0 ∧ (2:ℤ) ∣ completionOrder v (2*x+r+2*t) := by
  let D := -3*r^2-4*a
  let z := x+r/2
  let q := x^2+x*r+r^2+a
  have h₂ := (localTame_constants v hv).1
  have h₄ := (localTame_constants v hv).2.1
  have hD : D ≠ 0 := by
    intro he
    change ¬ (2:ℤ) ∣ completionOrder v D at ho
    rw [he,completionOrder,map_zero,WithZero.log_zero,neg_zero] at ho
    exact ho (dvd_zero _)
  have h₁ : w (3*r/2) = 1 := by
    have he : w ((3*r)^2) = 1 := by
      rw [show (3*r)^2 = D+4*(3*r^2+a) by unfold D; ring,
        (w).map_add_eq_of_lt_right (by rw [map_mul,h₄,hc,one_mul]; exact hd),
        map_mul,h₄,hc,one_mul]
    rw [map_pow] at he
    rw [map_div₀,h₂,div_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : (2:ℕ) ≠ 0)).mp he
  have hq : q = z^2-D/4 := by unfold q z D; ring
  have hδ : w (D/4) = w D := by rw [map_div₀,h₄,div_one]
  have hs : w (D/4) < w z ^ 2 := by
    rcases lt_trichotomy (w (D/4)) (w z ^ 2) with h|h|h
    · exact h
    · exact (ho (by
        change (2:ℤ) ∣ -(w D).log
        rw [←hδ,h,WithZero.log_pow,nsmul_eq_mul]
        omega)).elim
    have hz : w z < 1 := by
      by_contra! he
      exact (h.trans (hδ.trans_lt hd)).not_ge (one_le_pow₀ he)
    have h₅ : w (x-r) = 1 := by
      rw [show x-r = z + -(3*r/2) by unfold z; ring,
        (w).map_add_eq_of_lt_right (by rw [(w).map_neg,h₁]; exact hz),(w).map_neg,h₁]
    have h₆ : w q = w D := by
      rw [hq,sub_eq_add_neg,(w).map_add_eq_of_lt_right (by rw [map_pow,(w).map_neg]; exact h),
        (w).map_neg,hδ]
    change (2:ℤ) ∣ -(w ((x-r)*q)).log at hx
    rw [map_mul,h₅,h₆,one_mul] at hx
    exact (ho hx).elim
  obtain ⟨t,ht⟩ := kramer_square_perturb v hv z (D/4) hs
  rw [←hq] at ht
  have ht' : t ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide),hq,eq_comm,sub_eq_zero] at ht
    rw [ht.symm,map_pow] at hs
    exact lt_irrefl _ hs
  have hp : (2*x+r+2*t)*(2*x+r-2*t) = D := by unfold D q at *; linear_combination -4*ht
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (hp.symm ▸ hD)
  by_cases he : (2:ℤ) ∣ completionOrder v (2*x+r+2*t)
  · exact ⟨t,ht',ht,ha,he⟩
  refine ⟨-t,neg_ne_zero.mpr ht',by rw [neg_sq]; exact ht,?_,?_⟩
  · rw [mul_neg,←sub_eq_add_neg]; exact hb
  rw [mul_neg,←sub_eq_add_neg]
  change ¬ (2:ℤ) ∣ completionOrder v D at ho
  rw [←hp,completionOrder,map_mul,WithZero.log_mul ((w).ne_zero_iff.mpr ha)
    ((w).ne_zero_iff.mpr hb)] at ho
  unfold completionOrder at he ⊢
  omega

end SelmerRank.HigherRecord

