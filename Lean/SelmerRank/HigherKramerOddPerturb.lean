import SelmerRank.QuarticLowDiscSolubility
import SelmerRank.LocalSquareNeighborhood

/-! At an odd place a perturbation strictly smaller
than a nonzero square is again a square. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v

theorem kramer_odd_perturb (hv : (2:LocalResidue v) ≠ 0) (x y : F)
    (h : w y < w x ^ 2) : ∃ z : F, z^2 = x^2 - y := by
  have hx : x ≠ 0 := by
    intro e
    rw [e,map_zero,zero_pow (by decide)] at h
    exact h.not_ge zero_le
  let a := (x^2-y)/x^2
  have h₁ : w (a-1) < 1 := by
    rw [show a-1 = -y/x^2 by unfold a; field_simp; ring,
      map_div₀,(w).map_neg,map_pow,div_lt_iff₀ (pow_pos ((w).pos_iff.mpr hx) 2),one_mul]
    exact h
  have h₂ : w (a-1) ≤ residueThreshold (2*localNatOrder v 2+1) := by
    have h₀ : localNatOrder v 2 = 0 := by
      have ht : localValuation v ((2:LocalIntegers v):F) = 1 :=
        (localResidue_nonzero_iff_valuation_one v 2).mp (by rw [map_ofNat]; exact hv)
      simp [localNatOrder,ht]
    rw [h₀,show 2*0+1 = 1 by rfl]
    by_cases ht : a-1 = 0
    · rw [ht,map_zero]; exact zero_le
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr ht),residueThreshold,WithZero.exp_le_exp]
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr ht),←WithZero.exp_zero,WithZero.exp_lt_exp] at h₁
    omega
  obtain ⟨z,hz⟩ := square_of_close_one v a h₂
  exact ⟨z*x,by rw [mul_pow,hz,show a = (x^2-y)/x^2 from rfl,div_mul_cancel₀ _ (pow_ne_zero _ hx)]⟩

end SelmerRank.HigherRecord


