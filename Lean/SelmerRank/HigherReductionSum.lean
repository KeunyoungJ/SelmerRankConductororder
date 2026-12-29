import SelmerRank.HigherReductionBounds

/-! The sum of the three formal parameters on a chord has order at
least two in the larger of the two incoming parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {L : Type} [Field L] (A : ValuationSubring L) (W : WeierstrassCurve A)
local notation "w" => A.valuation
local notation "E" => W.map A.subtype

def formalLeading (C : WeierstrassCurve L) (r : L) :=
  1-C.a₂*r+C.a₄*r^2-C.a₆*r^3

def formalSum (C : WeierstrassCurve L) (r s : L) :=
  -C.a₁*r-C.a₂*s+C.a₃*r^2+2*C.a₄*r*s-3*C.a₆*r^2*s

theorem formal_sum_bounds (r s : L) (M : A.ValueGroup) (hM : M < 1)
    (hr : w r ≤ M^2) (hs : w s ≤ M^3) :
    w (formalLeading E r) = 1 ∧ w (formalSum E r s) ≤ M^2 := by
  have h₂ : M^2 < 1 := (pow_lt_one₀ zero_le hM (by decide : (2:ℕ) ≠ 0))
  have hm := h₂.le
  have hs' : w s ≤ M^2 := hs.trans (by rw [pow_succ _ 2]; exact mul_le_of_le_one_right zero_le hM.le)
  have hC (a : A) (x : L) : w ((a:L)*x) ≤ w x := by
    rw [map_mul]; exact mul_le_of_le_one_left zero_le (A.valuation_le_one a)
  have h₃ : w r^2 ≤ M^2 := by
    rw [pow_two]
    exact (mul_le_of_le_one_right zero_le (hr.trans hm)).trans hr
  have h₄ : w r^3 ≤ M^2 := by
    rw [pow_succ _ 2]
    exact (mul_le_of_le_one_right zero_le (hr.trans hm)).trans h₃
  constructor
  · have he : w (-(W.a₂:L)*r+(W.a₄:L)*r^2-(W.a₆:L)*r^3) ≤ M^2 := by
      apply (w).map_sub_le ((w).map_add_le ?_ ?_) ?_
      · rw [neg_mul,Valuation.map_neg]
        exact (hC _ _).trans hr
      · exact (hC W.a₄ _).trans (by rw [map_pow]; exact h₃)
      · exact (hC W.a₆ _).trans (by rw [map_pow]; exact h₄)
    rw [show formalLeading E r = 1+(-(W.a₂:L)*r+(W.a₄:L)*r^2-(W.a₆:L)*r^3) by
      simp [formalLeading]; ring,
      (w).map_add_eq_of_lt_left (he.trans_lt (by rw [map_one]; exact h₂)),map_one]
  · have ht : (2:L) ∈ A := by rw [show (2:L)=1+1 by ring]; exact add_mem (one_mem A) (one_mem A)
    have hc₂ : w (2:L) ≤ 1 := (A.valuation_le_one_iff _).mpr ht
    have hc₃ : w (3:L) ≤ 1 := (A.valuation_le_one_iff _).mpr (by rw [show (3:L)=2+1 by ring]; exact add_mem ht (one_mem A))
    unfold formalSum
    apply (w).map_sub_le ((w).map_add_le ((w).map_add_le ((w).map_sub_le ?_ ?_) ?_) ?_) ?_
    · rw [neg_mul,Valuation.map_neg]
      exact (hC W.a₁ _).trans hr
    · exact (hC W.a₂ _).trans hs'
    · exact (hC W.a₃ _).trans (by rw [map_pow]; exact h₃)
    · rw [map_mul,map_mul,map_mul]
      exact (mul_le_of_le_one_right zero_le (hs'.trans hm)).trans
        ((mul_le_of_le_one_left zero_le ((mul_le_of_le_one_left zero_le hc₂).trans
          (A.valuation_le_one W.a₄))).trans hr)
    · rw [map_mul,map_mul,map_mul,map_pow]
      exact (mul_le_of_le_one_right zero_le (hs'.trans hm)).trans
        ((mul_le_of_le_one_left zero_le ((mul_le_of_le_one_left zero_le hc₃).trans
          (A.valuation_le_one W.a₆))).trans h₃)

end SelmerRank.HigherRecord
