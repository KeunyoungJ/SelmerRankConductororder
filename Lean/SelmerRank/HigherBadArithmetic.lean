import SelmerRank.HigherBadPowers

/-! Combine the point and orbit contributions at the chosen powers. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical ENNReal
namespace SelmerRank.HigherRecord

variable {d e N k c : ℕ} {b ε s β η : ℝ}

def badExponent (e N : ℕ) (b β : ℝ) :=
  max (5/6-β/(8*e)) (max (5/6-1/(16*e*N)) (5/6-b/208))

theorem bad_exponent_bounds (he : 0 < e) (hN : 0 < N) (h : BadPowers d e N k c b ε s β η) :
    0 < badExponent e N b β ∧ badExponent e N b β < 5/6 := by
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hβ := h.cutoff
  have hb := h.window.positive
  exact ⟨lt_of_lt_of_le (by linarith [h.small] : 0 < 5/6-b/208)
    ((le_max_right _ _).trans (le_max_right _ _)),
    max_lt (sub_lt_self _ (by positivity)) (max_lt (sub_lt_self _ (by positivity)) (sub_lt_self _ (by positivity)))⟩

theorem bad_average_power (he : 0 < e) (hN : 0 < N) (h : BadPowers d e N k c b ε s β η)
    (L R B T A : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (hB : 0 < B) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (f m w : ℝ≥0∞) (hf : f ≠ ⊤) (hm : m ≠ ⊤) (hw : w ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 1 ≤ Z → ∀ n t : ℕ,
      (n:ℝ) ≤ L*Z^(5/6-β/(8*e))+R*Z^(5/6-1/(16*(e:ℝ)*N)) →
      (t:ℝ) ≤ T*Z^(5/6-b/104) →
      (n:ℝ≥0∞)*f+(t:ℝ≥0∞)*ENNReal.ofReal (A*(Z^β)^c*(B*Z)^η)*m*w ≤
        ENNReal.ofReal (C*Z^(badExponent e N b β)) := by
  let a := badExponent e N b β
  have ha : 0 < a := (bad_exponent_bounds he hN h).1
  refine ⟨(L+R)*f.toReal + T*A*B^η*m.toReal*w.toReal,by positivity,fun Z hZ n t hn ht => ?_⟩
  have hz := zero_lt_one.trans_le hZ
  have h₁ : (n:ℝ) ≤ (L+R)*Z^a := by
    unfold a badExponent
    rw [add_mul]
    exact hn.trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ (le_max_left _ _)) hL)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ
        ((le_max_left (5/6-1/(16*(e:ℝ)*N)) (5/6-b/208)).trans (le_max_right _ _))) hR))
  have h₂ : (t:ℝ)*(A*(Z^β)^c*(B*Z)^η) ≤ T*A*B^η*Z^a := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [Real.mul_rpow hB.le hz.le,←Real.rpow_mul_natCast hz.le]
    calc
      _ = T*A*B^η*Z^((5/6-b/104)+β*c+η) := by
        rw [Real.rpow_add hz,Real.rpow_add hz]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ
        (le_trans (by linarith [h.cost] : (5/6-b/104)+β*c+η ≤ 5/6-b/208)
          ((le_max_right _ _).trans (le_max_right _ _)))) (by positivity)
  have h₃ : (n:ℝ)*f.toReal + (t:ℝ)*(A*(Z^β)^c*(B*Z)^η)*m.toReal*w.toReal ≤
      ((L+R)*f.toReal + T*A*B^η*m.toReal*w.toReal)*Z^a := by
    refine (add_le_add (mul_le_mul_of_nonneg_right h₁ ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg)).trans_eq ?_
    ring
  have hh := ENNReal.ofReal_le_ofReal h₃
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal hf,ENNReal.ofReal_toReal hm,ENNReal.ofReal_toReal hw] at hh
  exact hh

end SelmerRank.HigherRecord
