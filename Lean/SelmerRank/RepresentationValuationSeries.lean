import SelmerRank.LocalDensitySeries

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField Topology

namespace SelmerRank

/-- Interpolate the codimension-two residue bound and the deep root-ball
bound, retaining a positive valuation saving and a summable prime exponent. -/
theorem weighted_singular_root_le {q e C u : ℝ} (hq : 1 ≤ q) (he : 0 < e)
    (hC : 0 ≤ C) (j : ℕ) (h₁ : u ≤ C*q^(-2:ℝ))
    (h₂ : u ≤ C*q^(-(j:ℝ)/e)) :
    q^((j:ℝ)/(4*e))*u ≤ C*q^(-5/4:ℝ)*(q^(-1/(8*e)))^j := by
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have he' : (j:ℝ)/(4*e) - (5/4+ (j:ℝ)*(3/8)/e) =
      -5/4 - (j:ℝ)/(8*e) := by field_simp; ring
  have h : u ≤ C*q^(-(5/4+(j:ℝ)*(3/8)/e)) := by
    by_cases hj : (j:ℝ) ≤ 2*e
    · refine h₁.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq ?_) hC)
      have hd : (j:ℝ)/e ≤ 2 := (div_le_iff₀ he).mpr (by linarith)
      have h' : (j:ℝ)*(3/8)/e = (3/8)*((j:ℝ)/e) := by ring
      rw [h']
      linarith
    · refine h₂.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq ?_) hC)
      have hd : 2 ≤ (j:ℝ)/e := (le_div_iff₀ he).mpr (by linarith)
      have h' : (j:ℝ)*(3/8)/e = (3/8)*((j:ℝ)/e) := by ring
      rw [h',neg_div]
      linarith
  calc
    _ ≤ q^((j:ℝ)/(4*e)) * (C*q^(-(5/4+(j:ℝ)*(3/8)/e))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hq'.le,← mul_assoc, mul_comm (q^((j:ℝ)/(4*e))) C,
        mul_assoc,← Real.rpow_add hq',mul_assoc C,← Real.rpow_add hq']
      congr 2
      field_simp
      ring

/-- Smooth residue classes lift with the full congruence order. At orders
at least two their weighted masses have the same summable majorant. -/
theorem weighted_smooth_root_le {q e C u : ℝ} (hq : 1 ≤ q) (he : 1 ≤ e)
    (hC : 0 ≤ C) (j : ℕ) (hj : 2 ≤ j) (h : u ≤ C*q^(-(j:ℝ))) :
    q^((j:ℝ)/(4*e))*u ≤ C*q^(-5/4:ℝ)*(q^(-1/(8*e)))^j := by
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have he' : 0 < e := zero_lt_one.trans_le he
  have hj' : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  have hje : (j:ℝ)/e ≤ j := (div_le_iff₀ he').mpr (by nlinarith)
  calc
    _ ≤ q^((j:ℝ)/(4*e))*(C*q^(-(j:ℝ))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = C*q^((j:ℝ)/(4*e)-(j:ℝ)) := by
      rw [← mul_assoc,mul_comm (q^((j:ℝ)/(4*e))) C,mul_assoc,← Real.rpow_add hq',sub_eq_add_neg]
    _ ≤ C*q^(-5/4-(j:ℝ)/(8*e)) := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq ?_) hC
      have h₁ : (j:ℝ)/(4*e) = ((j:ℝ)/e)/4 := by ring
      have h₂ : (j:ℝ)/(8*e) = ((j:ℝ)/e)/8 := by ring
      rw [h₁,h₂]
      linarith
    _ = _ := by
      rw [← Real.rpow_mul_natCast hq'.le,mul_assoc,← Real.rpow_add hq']
      congr 2
      field_simp
      ring

end SelmerRank
