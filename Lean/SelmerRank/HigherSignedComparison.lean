import SelmerRank.HigherVolumeSum
import SelmerRank.OneSidedShell

/-! A real-valued signed upper comparison. The volume error is
two-sided, while the truncation of the stabilizer count is one-sided. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open NumberField MeasureTheory
open scoped Classical ENNReal NumberField
namespace SelmerRank.HigherSiegel

theorem real_truncation (A M : ℝ≥0∞) (V E : ℝ) (hV : 0 < V)
    (hM : M ≠ ⊤) (ha : A ≤ M) (hm : M ≤ A + ENNReal.ofReal E) (he : 0 ≤ E) :
    0 ≤ M.toReal / V - A.toReal / V ∧ M.toReal / V - A.toReal / V ≤ E / V := by
  have ha' := ne_top_of_le_ne_top hM ha
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha',ENNReal.ofReal_ne_top⟩) hm
  rw [ENNReal.toReal_add ha' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he] at h
  rw [←sub_div]
  exact ⟨div_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hM ha)) hV.le,
    div_le_div_of_nonneg_right (by linarith) hV.le⟩

theorem normalized_count {I : Type} [Fintype I] (V A : ℝ≥0∞)
    (hv : V ≠ 0) (hV : V ≠ ⊤) (b : I → ℕ) (hb : ∀ i, 0 < b i)
    (E : ℝ) (he : 0 ≤ E)
    (ha : A ≤ V * ∑ i, (b i:ℝ≥0∞)⁻¹)
    (hm : V * ∑ i, (b i:ℝ≥0∞)⁻¹ ≤ A + ENNReal.ofReal E) :
    0 ≤ (∑ i, (b i:ℝ)⁻¹) - A.toReal/V.toReal ∧
      (∑ i, (b i:ℝ)⁻¹) - A.toReal/V.toReal ≤ E/V.toReal := by
  have hbi (i : I) : (b i:ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast (hb i).ne')
  have hf : (∑ i, (b i:ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ => hbi i)
  have hv' := ENNReal.toReal_pos hv hV
  have h := real_truncation A _ V.toReal E hv' (ENNReal.mul_ne_top hV hf) ha hm he
  rw [ENNReal.toReal_mul,mul_div_cancel_left₀ _ hv'.ne',ENNReal.toReal_sum (fun i _ => hbi i)] at h
  simpa only [ENNReal.toReal_inv,ENNReal.toReal_natCast] using h

theorem signed_compare (A M V U c B D E Z b : ℝ) (hc : 0 ≤ c)
    (hm : M - A ≤ E*Z^b)
    (hbody : A - c*U ≤ B*Z^b) (hvol : |V-U| ≤ D*Z^b) :
    M - c*V ≤ (E + B + c*D)*Z^b := by
  have h := mul_le_mul_of_nonneg_left ((neg_le_abs (V-U)).trans hvol) hc
  linarith

variable {K : Type} [Field K] [NumberField K]

theorem raw_upper (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (A M V R : ℝ → ℝ → ℝ) (c B D E b Z₀ : ℝ)
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : 0 < b) (hb' : b < 5/6) (hZ₀ : 2 ≤ Z₀)
    (hcount : ∀ X Z, 0 < X → Z₀ ≤ Z → Centered.rawDifference hC m m U X Z = M X Z - c*V X Z)
    (hbody : ∀ X Z, 0 < X → Z₀ ≤ Z → A X Z - c*R X Z ≤ B*Z^b)
    (htail : ∀ X Z, 0 < X → Z₀ ≤ Z → M X Z - A X Z ≤ E*Z^b)
    (hvol : ∀ X Z, 0 < X → Z₀ ≤ Z → |V X Z - R X Z| ≤ D*Z^b) :
    OneSidedRank.RawUpper hC m U := by
  refine ⟨b,E+B+c*D,Z₀,hb,hb',by positivity,hZ₀,fun X Z hX hZ => ?_⟩
  rw [hcount X Z hX hZ]
  exact signed_compare _ _ _ _ _ _ _ _ _ _ hc (htail X Z hX hZ)
    (hbody X Z hX hZ) (hvol X Z hX hZ)

end SelmerRank.HigherSiegel
