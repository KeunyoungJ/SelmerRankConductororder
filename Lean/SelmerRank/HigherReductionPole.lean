import SelmerRank.PointReduction

/-! A nonintegral affine point on an integral Weierstrass model has
both coordinates in the maximal ideal in the chart at infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank.HigherRecord
variable {L : Type} [Field L] (A : ValuationSubring L) (W : WeierstrassCurve A)
local notation "w" => A.valuation
local notation "E" => WeierstrassCurve.toAffine (W.map A.subtype)

theorem reduction_pole_orders (x y : L) (he : (E).Equation x y)
    (h : ¬(x ∈ A ∧ y ∈ A)) :
    1 < w x ∧ w x < w y ∧ w y^2 = w x^3 := by
  rw [Affine.equation_iff] at he
  change y^2 + (W.a₁:L)*x*y + (W.a₃:L)*y =
    x^3 + (W.a₂:L)*x^2 + (W.a₄:L)*x + (W.a₆:L) at he
  have hx : 1 < w x ∨ 1 < w y := by
    simpa only [←A.valuation_le_one_iff,not_and_or,not_le] using h
  have ht : w x < w y := by
    by_contra! hi
    have h₁ := hx.elim id (fun e => e.trans_le hi)
    have h₂ : w x^2 < w x^3 := by
      rw [pow_succ _ 2]
      exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans h₁) _) h₁
    have h₃ : w x < w x^2 := by
      rw [pow_two]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans h₁) h₁
    have hn : w (x^3) ≤ w x^2 := by
      rw [show x^3 = y^2 + (W.a₁:L)*x*y + (W.a₃:L)*y - (W.a₂:L)*x^2 -
        (W.a₄:L)*x - (W.a₆:L) from by linear_combination -he]
      apply (w).map_sub_le ((w).map_sub_le ((w).map_sub_le ((w).map_add_le ((w).map_add_le ?_ ?_) ?_) ?_) ?_)
      · exact (A.valuation_le_one W.a₆).trans (h₁.trans h₃).le
      · rw [map_pow]
        exact pow_le_pow_left₀ zero_le hi _
      · rw [map_mul,map_mul,pow_two]
        exact mul_le_mul' (mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₁)) hi
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₃)).trans (hi.trans h₃.le)
      · rw [map_mul,map_pow]
        exact mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₂)
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₄)).trans h₃.le
    rw [map_pow] at hn
    exact h₂.not_ge hn
  have hy : 1 < w y := hx.elim (fun e => e.trans ht) id
  have hl : w (y^2 + (W.a₁:L)*x*y + (W.a₃:L)*y) = w y^2 := by
    have h₁ : w ((W.a₁:L)*x*y) < w (y^2) := by
      rw [map_mul,map_mul,map_pow,pow_two]
      exact mul_lt_mul_of_pos_right
        ((mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₁)).trans_lt ht) (zero_lt_one.trans hy)
    have h₂ : w ((W.a₃:L)*y) < w (y^2) := by
      rw [map_mul,map_pow,pow_two]
      exact (mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₃)).trans_lt
        (lt_mul_of_one_lt_right (zero_lt_one.trans hy) hy)
    rw [(w).map_add_eq_of_lt_left ((w).map_add_eq_of_lt_left h₁ ▸ h₂),
      (w).map_add_eq_of_lt_left h₁,map_pow]
  have h₁ : 1 < w x := by
    by_contra! hn
    have hx' := (A.valuation_le_one_iff x).mp hn
    rw [he] at hl
    have hv : w (x^3 + (W.a₂:L)*x^2 + (W.a₄:L)*x + (W.a₆:L)) ≤ 1 :=
      (A.valuation_le_one_iff _).mpr (by exact add_mem (add_mem (add_mem (pow_mem hx' _)
        (mul_mem W.a₂.property (pow_mem hx' _))) (mul_mem W.a₄.property hx')) W.a₆.property)
    exact (one_lt_pow₀ hy (by decide : (2:ℕ) ≠ 0)).not_ge (hl ▸ hv)
  refine ⟨h₁,ht,?_⟩
  rw [he] at hl
  have h₂ : w x^2 < w x^3 := by
    rw [pow_succ _ 2]
    exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans h₁) _) h₁
  have h₃ : w x < w x^2 := by
    rw [pow_two]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans h₁) h₁
  have hu : w ((W.a₂:L)*x^2) < w (x^3) := by
    rw [map_mul,map_pow,map_pow]
    exact (mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₂)).trans_lt h₂
  have h₄ : w ((W.a₄:L)*x) < w (x^3) := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₄)).trans_lt (h₃.trans h₂)
  have h₆ : w (W.a₆:L) < w (x^3) := by
    rw [map_pow]
    exact (A.valuation_le_one W.a₆).trans_lt (h₁.trans (h₃.trans h₂))
  have hq := (w).map_add_eq_of_lt_left hu
  have hp := (w).map_add_eq_of_lt_left (hq ▸ h₄)
  rw [(w).map_add_eq_of_lt_left (hp ▸ hq ▸ h₆),hp,hq,map_pow] at hl
  exact hl.symm

end SelmerRank.HigherRecord
