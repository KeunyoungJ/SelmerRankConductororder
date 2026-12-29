import SelmerRank.RawRecordTail
import SelmerRank.RecordSieve

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The count of raw pairs omitted by the norm truncation has a uniform
power saving. The fixed content and special-prime constants are absorbed
by the threshold. -/
theorem rawRecordNorm_powerSaving (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (hS : wildPlaces K ∪ contentSupport a ⊆ S)
    (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 1 ≤ Z →
      (((rawPairs a Z).filter fun p => orderProduct (recordFixedOrder a S)*Z^b < rawRecordNorm S p).card:ℝ) ≤
        C*Z^(5/6-b/52) := by
  let s := 1+b/104
  have hs : 1 < s := by dsimp [s]; linarith
  obtain ⟨C,hC0,hC'⟩ := rawRecordNorm_tail hA hC a S hS hs
  refine ⟨2*C,by positivity,fun Z hZ => ?_⟩
  have hZ0 := zero_lt_one.trans_le hZ
  have hh := hC' Z (Z^b) hZ0 (by positivity)
  rw [← Real.rpow_mul hZ0.le,← Real.rpow_mul hZ0.le,← Real.rpow_sub hZ0,← Real.rpow_sub hZ0] at hh
  have he₁ : s-1/6-b*(s/26) ≤ 5/6-b/52 := by dsimp [s]; nlinarith
  have he₂ : (5/6:ℝ)-b*(1/8) ≤ 5/6-b/52 := by linarith
  refine hh.trans (le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (Real.rpow_le_rpow_of_exponent_le hZ he₁)
      (Real.rpow_le_rpow_of_exponent_le hZ he₂)) hC0) (le_of_eq ?_))
  ring

end SelmerRank
