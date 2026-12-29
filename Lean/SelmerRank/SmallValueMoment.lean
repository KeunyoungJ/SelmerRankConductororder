import SelmerRank.ArchLocalTail
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SelmerRank

/-- A finite measure with a power-law small-value bound has the indicated
negative moment. The dyadic proof is independent of the underlying space. -/
theorem negativeMoment_of_smallValues {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {C : ℝ≥0∞} (hC : C < ∞) {d a : ℝ} (ha : 0 < a) (had : a < d)
    (hsmall : ∀ e : ℝ, 0 < e → e ≤ 1 →
      μ {x | f x ≤ e} ≤ C*ENNReal.ofReal (e^d)) :
    ∫⁻ x, ENNReal.ofReal (f x^(-a)) ∂μ < ∞ := by
  let T := fun k : ℕ => ((1/2:ℝ)^k)
  have ht (k : ℕ) : 0 < T k := pow_pos (by norm_num) _
  have ht1 (k : ℕ) : T k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let g := fun k : ℕ => {x | f x ≤ T k}.indicator (fun _ => ENNReal.ofReal ((T (k+1))^(-a)))
  have hg (k : ℕ) : Measurable (g k) :=
    measurable_const.indicator (measurableSet_le hf measurable_const)
  have hgeom : Summable (fun k : ℕ => (T (k+1))^(-a) * (T k)^d) := by
    have hr : (1/2:ℝ)^(d-a) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr had)
    let r := (1/2:ℝ)^(d-a)
    have hh := (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr).mul_left ((1/2:ℝ)^(-a))
    apply hh.congr
    intro k
    dsimp [T,r]
    rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num),
      ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/2:ℝ)),
      ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/2:ℝ)),
      ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (1/2:ℝ)),← Real.rpow_add (by norm_num : 0 < (1/2:ℝ))]
    rw [mul_comm _ ((1/2:ℝ)^(-a)),mul_assoc,← Real.rpow_add (by norm_num : 0 < (1/2:ℝ))]
    rw [← Real.rpow_add (by norm_num : 0 < (1/2:ℝ))]
    congr 1
    ring
  have hpoint (x : Ω) : ENNReal.ofReal (f x^(-a)) ≤ 1 + ∑' k, g k x := by
    by_cases h0 : f x = 0
    · simp [h0,Real.zero_rpow (neg_ne_zero.mpr ha.ne')]
    · have hx : 0 < f x := lt_of_le_of_ne (hn x) (Ne.symm h0)
      by_cases h1 : 1 ≤ f x
      · have hh := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr ha.le)
        exact ((ENNReal.ofReal_le_ofReal hh).trans_eq ENNReal.ofReal_one).trans (le_self_add)
      · obtain ⟨k,hk₁,hk₂⟩ := exists_nat_pow_near_of_lt_one hx (le_of_not_ge h1)
            (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
        have hupper : f x ≤ T k := hk₂
        have hlower : T (k+1) ≤ f x := hk₁.le
        have hh : ENNReal.ofReal (f x^(-a)) ≤ g k x := by
          rw [show g k x = ENNReal.ofReal ((T (k+1))^(-a)) from
            indicator_of_mem hupper _]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (ht (k+1)) hlower (neg_nonpos.mpr ha.le))
        exact hh.trans ((ENNReal.le_tsum (f := fun k => g k x) k).trans le_add_self)
  apply lt_of_le_of_lt (lintegral_mono hpoint)
  rw [lintegral_add_left measurable_const,lintegral_const,lintegral_tsum (fun k => (hg k).aemeasurable),one_mul]
  apply ENNReal.add_lt_top.mpr
  refine ⟨measure_lt_top _ _,?_⟩
  have hh : (∑' k, ∫⁻ x, g k x ∂μ) ≤
      C*(∑' k, ENNReal.ofReal ((T (k+1))^(-a)*(T k)^d)) := by
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [show (∫⁻ x, g k x ∂μ) =
      ENNReal.ofReal ((T (k+1))^(-a))*μ {x | f x ≤ T k} from
      lintegral_indicator_const (measurableSet_le hf measurable_const) _]
    calc
      _ ≤ ENNReal.ofReal ((T (k+1))^(-a))*(C*ENNReal.ofReal ((T k)^d)) :=
        mul_le_mul_of_nonneg_left (hsmall (T k) (ht k) (ht1 k)) zero_le
      _ = _ := by rw [ENNReal.ofReal_mul (Real.rpow_nonneg (ht (k+1)).le _)]; ac_rfl
  refine hh.trans_lt (ENNReal.mul_lt_top hC ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (Real.rpow_nonneg (ht (k+1)).le _) (Real.rpow_nonneg (ht k).le _)) hgeom]
  exact ENNReal.ofReal_lt_top

end SelmerRank
