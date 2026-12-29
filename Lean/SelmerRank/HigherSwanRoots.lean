import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A fixed root has a nearby root under perturbation of a monic
polynomial of fixed positive degree. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Filter Polynomial
open scoped Classical Topology
namespace SelmerRank.HigherRecord
variable {E : Type} [NormedField E] [IsAlgClosed E]

theorem near_polynomial_root {D : Type} [TopologicalSpace D] (f : D → E[X]) (a : D)
    (hmon : ∀ b, (f b).Monic) (hdeg : ∀ b, (f b).natDegree = (f a).natDegree)
    (hn : 0 < (f a).natDegree) (hc : ∀ i, ContinuousAt (fun b => (f b).coeff i) a)
    (x : E) (hx : (f a).eval x = 0) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ b in 𝓝 a, ∃ y : E, (f b).eval y = 0 ∧ ‖x-y‖ < r := by
  let n := (f a).natDegree
  let c := max ‖x‖ 1
  have hc' : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := (r/c)^n / ((n:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have h : ∀ᶠ b in 𝓝 a, ∀ i ∈ Finset.range (n+1), ‖(f b).coeff i - (f a).coeff i‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro i _
    simpa [Metric.mem_ball,dist_eq_norm] using (hc i).eventually (Metric.ball_mem_nhds ((f a).coeff i) he)
  filter_upwards [h] with b hb
  have hi (i : ℕ) : ‖(f b).coeff i - (f a).coeff i‖ < ε := by
    by_cases h' : i ∈ Finset.range (n+1)
    · exact hb i h'
    rw [Finset.mem_range] at h'
    rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact Nat.lt_of_succ_le (not_lt.mp h')),
      coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.mp h')),sub_zero,norm_zero]
    exact he
  obtain ⟨y,hy,hd⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt he hx (hmon a) (hmon b)
    (hdeg b) hi (IsAlgClosed.splits _)
  refine ⟨y,(mem_roots (hmon b).ne_zero).mp hy,hd.trans_eq ?_⟩
  change (((n:ℝ)+1)*ε) ^ (n:ℝ)⁻¹ * c = r
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold ε
  rw [mul_div_cancel₀ _ (by positivity),←Real.rpow_natCast_mul (by positivity),
    mul_inv_cancel₀ hn',Real.rpow_one,div_mul_cancel₀ _ hc'.ne']

end SelmerRank.HigherRecord

