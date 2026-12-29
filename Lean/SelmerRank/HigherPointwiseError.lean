import SelmerRank.HigherErrorPowers

/-! The use of a nonnegative pair volume and the uniform upper
estimate for a finite family of archimedean windows. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K]

theorem pairEstimate_abs (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (L : ℝ → ℝ → ℝ) (hL : PairEstimate hC U L) :
    PairEstimate hC U (fun X Z => |L X Z|) := by
  obtain ⟨⟨A,hA,h⟩,hs⟩ := hL
  refine ⟨⟨A,hA,fun X Z hX hZ => by rw [abs_abs]; exact h X Z hX hZ⟩,fun c => ?_⟩
  obtain ⟨b,B,T,hb,hb',hB,hT,hc⟩ := hs c
  refine ⟨b,B,T,hb,hb',hB,hT,fun X Z hX hZ => ?_⟩
  have he : 0 ≤ pairSum hC U c X Z := Finset.sum_nonneg fun p _ =>
    (hU X (pairClass p)).elim (fun e => e.ge) (fun e => e.symm ▸ zero_le_one)
  exact (show |pairSum hC U c X Z - (|L X Z|)| ≤ |pairSum hC U c X Z - L X Z| by
    simpa [abs_of_nonneg he] using abs_abs_sub_abs_le_abs_sub (pairSum hC U c X Z) (L X Z)).trans
    (hc X Z hX hZ)

theorem pointwise_error {J : Type} [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (C : J → ℝ)
    (Z t : ℝ) (A B : J → ℝ)
    (h : ∀ j, A j ≤ B j + C j * Z^t)
    (μ : ℝ≥0∞) (hμ : μ ≠ ⊤) (hμ' : μ ≠ 0) (L : ℝ)
    (hL : ∑ j, a j * B j ≤ μ.toReal * L) :
    ∑ j, a j * A j ≤ μ.toReal * (L + ((∑ j, a j * C j) / μ.toReal) * Z^t) := by
  have hp := ENNReal.toReal_pos hμ' hμ
  refine (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (ha j))).trans ?_
  simp_rw [mul_add,←mul_assoc]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,mul_div_cancel₀ _ hp.ne']
  exact add_le_add hL le_rfl

end SelmerRank.HigherSiegel
