import SelmerRank.LocalTransfer

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

/-- The size comparison for the rank bound without Sha finiteness, derived from the
two factors in the Kummer formula. A2 and A4 can include rational torsion. -/
theorem difference_of_kummer_sizes (m : ℕ) (S2 S4 A2 A4 : ℝ)
    (ha : 1 ≤ A2) (hb : A2 ≤ A4)
    (h2 : S2 = 2^m*A2) (h4 : S4 = 4^m*A4) :
    (4 : ℝ)^m-2^m ≤ S4-S2 := by
  have hp : (2 : ℝ)^m ≤ 4^m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hp)
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ (4 : ℝ)^m by positivity)
  rw [h2,h4]
  nlinarith

theorem difference_of_kummer_factors (m : ℕ) (S2 S4 t2 t4 a2 a4 : ℝ)
    (ht : 1 ≤ t2) (ha : 1 ≤ a2) (htt : t2 ≤ t4) (haa : a2 ≤ a4)
    (h2 : S2 = 2^m*t2*a2) (h4 : S4 = 4^m*t4*a4) :
    (4 : ℝ)^m-2^m ≤ S4-S2 := by
  apply difference_of_kummer_sizes m S2 S4 (t2*a2) (t4*a4)
  · exact one_le_mul_of_one_le_of_one_le ht ha
  · exact mul_le_mul htt haa (by linarith) (by linarith)
  · rw [h2]; ring
  · rw [h4]; ring

def rootSign (negative : Bool) : ℝ := if negative then -1 else 1

theorem paritySign (n : ℕ) : (-1 : ℝ)^n = 1-2*parity n := by
  have hn : n = n%2+2*(n/2) := by omega
  have hp : (-1 : ℝ)^n = (-1 : ℝ)^(n%2) := by
    conv_lhs => rw [hn]
    rw [pow_add,pow_mul]
    norm_num
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h | h <;> norm_num [hp,parity,h]

/-- Convert the relative root-number formula to the partition identity used
by parityWeight_sum. No finiteness of Sha or absolute rank parity is used. -/
theorem relativeParity_of_sign_product (m n : ℕ) (a b : Bool)
    (h : (-1 : ℝ)^(m+n) = rootSign a * rootSign b) :
    parity m = parity n ↔ a = b := by
  rw [pow_add,paritySign,paritySign] at h
  cases a <;> cases b <;>
    rcases parity_cases m with hm | hm <;>
    rcases parity_cases n with hn | hn
  all_goals norm_num [rootSign,hm,hn] at h
  all_goals norm_num [hm,hn]

theorem absParity_of_rootSign (n : ℕ) (a : Bool)
    (h : (-1 : ℝ)^n = rootSign a) :
    a = decide (n % 2 = 1) := by
  rw [paritySign] at h
  have hn : n%2 = 0 ∨ n%2 = 1 := by omega
  cases a <;> rcases hn with hn | hn
  all_goals norm_num [parity,rootSign,hn] at h
  all_goals norm_num [hn]

variable {K : Type} [Field K] [NumberField K] (F : Family K)

theorem relativeParity_of_root_twists (Γ : Subgroup (SquareClasses K)) (m : IsoClass K → ℕ)
    (hrel : ∀ (p q : Pair K) (d : Kˣ), squareClass d ∈ Γ →
      p.val.1 ≠ 0 → p.val.2 ≠ 0 →
      q.val.1 = (d : K)^2*p.val.1 → q.val.2 = (d : K)^3*p.val.2 →
      (-1 : ℝ)^(m (Quotient.mk (scale K 2) p) + m (Quotient.mk (scale K 2) q)) =
        rootSign (F.negative (Quotient.mk (scale K 2) p)) *
          rootSign (F.negative (Quotient.mk (scale K 2) q))) :
    RelativeParity F (twistPartition Γ) m := by
  apply relativeParity_of_twists
  intro p q d hd hp1 hp2 hq1 hq2
  exact relativeParity_of_sign_product _ _ _ _ (hrel p q d hd hp1 hp2 hq1 hq2)

end SelmerRank
