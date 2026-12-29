import SelmerRank.WeightedTail

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical

namespace SelmerRank

/-- A double-limit approximation with the truncation chosen before X. -/
theorem limit_of_approximants {I : Type} (b : ℝ → ℝ) (a : I → ℝ → ℝ) (k : I → ℝ)
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 (k i)))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ᶠ X in atTop, dist (b X) (a i X) ≤ ε) :
    ∃ κ, Tendsto b atTop (𝓝 κ) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨i,hi⟩ := happrox (ε/8) (by positivity)
  have hh := (Metric.tendsto_nhds.mp (ha i)) (ε/8) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hi.and hh)
  refine ⟨N,?_⟩
  intro X hX Y hY
  obtain ⟨h1,h2⟩ := hN X hX
  obtain ⟨h3,h4⟩ := hN Y hY
  have ht1 := dist_triangle (b X) (a i X) (k i)
  have ht2 := dist_triangle (b Y) (a i Y) (k i)
  have ht3 := dist_triangle_right (b X) (b Y) (k i)
  linarith

/-- The common limiting mass is preserved under a weighted approximation. -/
theorem weighted_limit_of_approximants {I : Type} (b f : ℝ → ℝ)
    (a g : I → ℝ → ℝ) (k : I → ℝ) (κ σ : ℝ)
    (hb : Tendsto b atTop (𝓝 κ))
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 (k i)))
    (hg : ∀ i, Tendsto (g i) atTop (𝓝 (σ*k i)))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ᶠ X in atTop,
      dist (b X) (a i X) ≤ ε ∧ dist (f X) (g i X) ≤ ε) :
    Tendsto f atTop (𝓝 (σ*κ)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε/(4*(1+|σ|))
  have hδ : 0 < δ := by positivity
  have hbound : 2 * δ + |σ| * δ < ε := by
    have hden : 0 < 4*(1+|σ|) := by positivity
    have hEq : δ*(4*(1+|σ|)) = ε := by
      dsimp [δ]
      exact div_mul_cancel₀ _ hden.ne'
    nlinarith [abs_nonneg σ, mul_nonneg hδ.le (abs_nonneg σ)]
  obtain ⟨i,hi⟩ := happrox δ hδ
  have hki : dist κ (k i) ≤ δ := le_of_tendsto (hb.dist (ha i)) (hi.mono fun _ h => h.1)
  have hki' : dist (σ*k i) (σ*κ) ≤ |σ| * δ := by
    rw [Real.dist_eq,← mul_sub,abs_mul]
    rw [dist_comm,Real.dist_eq] at hki
    exact mul_le_mul_of_nonneg_left hki (abs_nonneg _)
  filter_upwards [hi, (Metric.tendsto_nhds.mp (hg i)) δ hδ] with X hX hG
  have h1 := dist_triangle (f X) (g i X) (σ*k i)
  have h2 := dist_triangle (f X) (σ*k i) (σ*κ)
  linarith [hX.2]

variable {K : Type} [Field K] [NumberField K] (F : Family K) (h : FiniteCutoffs F)

def weightedError (W U : ℝ → IsoClass K → ℝ) (m : ℕ) : ℝ → ℝ :=
  weightAverage F h (fun X E => selmerSize F m E * |W X E-U X E|)

/-- Absolute weighted error controls the distance of the two averages. -/
theorem weighted_distance_le (W U : ℝ → IsoClass K → ℝ) (m : ℕ) (X : ℝ) :
    dist (weightedSelmer F h W m X) (weightedSelmer F h U m X) ≤
      weightedError F h W U m X := by
  rw [Real.dist_eq]
  unfold weightedSelmer weightedError weightAverage
  rw [← mean_sub]
  unfold mean
  rw [abs_div,abs_of_nonneg (show 0 ≤ ((sample F h X).card : ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro E _
  rw [← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ selmerSize F m E by positivity)]
  exact le_of_eq (mul_comm _ _)

/-- The m=1 weight is the probability mass itself. -/
theorem weightAverage_eq_weighted_one (hS1 : ∀ E, selmerSize F 1 E = 1)
    (W : ℝ → IsoClass K → ℝ) : weightAverage F h W = weightedSelmer F h W 1 := by
  funext X
  unfold weightedSelmer weightAverage
  simp [hS1]

/-- H, lem:balanced. Given the local test limits and the vanishing weighted
truncation error, all Selmer moments use the same matching mass. -/
theorem balancedLimits_of_tests {I : Type} (W : ℝ → IsoClass K → ℝ)
    (U : I → ℝ → IsoClass K → ℝ) (k : I → ℝ)
    (hS1 : ∀ E, selmerSize F 1 E = 1)
    (hTest : ∀ i m, 1 ≤ m → m ≤ 5 →
      Tendsto (weightedSelmer F h (U i) m) atTop (𝓝 (meanCoefficient m*k i)))
    (hError : ∀ (ε : ℝ), 0 < ε → ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      ∃ i, ∀ᶠ X in atTop, weightedError F h W (U i) 1 X ≤ ε ∧
        weightedError F h W (U i) m X ≤ ε) :
    ∃ κ, Tendsto (weightAverage F h W) atTop (𝓝 κ) ∧
      ∀ m, 1 ≤ m → m ≤ 5 →
        Tendsto (weightedSelmer F h W m) atTop (𝓝 (meanCoefficient m*κ)) := by
  let a := fun i => weightedSelmer F h (U i) 1
  have ha (i : I) : Tendsto (a i) atTop (𝓝 (k i)) := by
    simpa [a,meanCoefficient] using hTest i 1 (by decide) (by decide)
  have hA : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ᶠ X in atTop,
      dist (weightAverage F h W X) (a i X) ≤ ε := by
    intro ε he
    obtain ⟨i,hi⟩ := hError ε he 1 (by decide) (by decide)
    refine ⟨i,hi.mono ?_⟩
    intro X hX
    rw [weightAverage_eq_weighted_one F h hS1 W]
    exact (weighted_distance_le F h W (U i) 1 X).trans hX.1
  obtain ⟨κ,hκ⟩ := limit_of_approximants (weightAverage F h W) a k ha hA
  refine ⟨κ,hκ,?_⟩
  intro m hm₁ hm₅
  apply weighted_limit_of_approximants (weightAverage F h W) (weightedSelmer F h W m)
    a (fun i => weightedSelmer F h (U i) m) k κ (meanCoefficient m) hκ ha
    (fun i => hTest i m hm₁ hm₅)
  intro ε he
  obtain ⟨i,hi⟩ := hError ε he m hm₁ hm₅
  refine ⟨i,hi.mono ?_⟩
  intro X hX
  rw [weightAverage_eq_weighted_one F h hS1 W]
  exact ⟨(weighted_distance_le F h W (U i) 1 X).trans hX.1,
    (weighted_distance_le F h W (U i) m X).trans hX.2⟩

section BadEvents

variable {I : Type} (W : ℝ → IsoClass K → ℝ) (U : I → ℝ → IsoClass K → ℝ)
variable (bad : I → ℝ → IsoClass K → Prop)

def badWeight (i : I) (X : ℝ) (E : IsoClass K) : ℝ := ind (bad i X E)

theorem weightedError_le_bad
    (hpoint : ∀ i X E, E ∈ sample F h X →
      |W X E-U i X E| ≤ badWeight bad i X E)
    (i : I) (m : ℕ) (X : ℝ) :
    weightedError F h W (U i) m X ≤ weightedSelmer F h (badWeight bad i) m X := by
  apply mean_mono
  intro E hE
  change selmerSize F m E * |W X E-U i X E| ≤ badWeight bad i X E * selmerSize F m E
  rw [mul_comm (badWeight bad i X E)]
  exact mul_le_mul_of_nonneg_left (hpoint i X E hE) (by positivity)

/-- For the truncation in lem:balanced, the discarded events have measure
tending to zero. Their weighted limits must hold with the actual S_m. -/
theorem balancedLimits_of_bad_events (k e : I → ℝ)
    (hS1 : ∀ E, selmerSize F 1 E = 1)
    (hTest : ∀ i m, 1 ≤ m → m ≤ 5 →
      Tendsto (weightedSelmer F h (U i) m) atTop (𝓝 (meanCoefficient m*k i)))
    (hBad : ∀ i m, 1 ≤ m → m ≤ 5 →
      Tendsto (weightedSelmer F h (badWeight bad i) m) atTop (𝓝 (meanCoefficient m*e i)))
    (hpoint : ∀ i X E, E ∈ sample F h X →
      |W X E-U i X E| ≤ badWeight bad i X E)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ i, e i < ε) :
    ∃ κ, Tendsto (weightAverage F h W) atTop (𝓝 κ) ∧
      ∀ m, 1 ≤ m → m ≤ 5 →
        Tendsto (weightedSelmer F h W m) atTop (𝓝 (meanCoefficient m*κ)) := by
  apply balancedLimits_of_tests F h W U k hS1 hTest
  intro ε hε m hm₁ hm₅
  obtain ⟨i,hi⟩ := hsmall (ε/8) (by positivity)
  have hnon : 0 ≤ e i := by
    have hlim := hBad i 1 (by decide) (by decide)
    have h' : Tendsto (weightedSelmer F h (badWeight bad i) 1) atTop (𝓝 (e i)) := by
      simpa [meanCoefficient] using hlim
    apply ge_of_tendsto h'
    filter_upwards with X
    unfold weightedSelmer weightAverage mean badWeight
    exact div_nonneg (Finset.sum_nonneg fun E _ =>
      mul_nonneg (ind_bounds (bad i X E)).1 (by positivity)) (by positivity)
  have hm : meanCoefficient m ≤ 7 := by
    interval_cases m <;> norm_num [meanCoefficient] at *
  have hsmall' : meanCoefficient m*e i < ε := by nlinarith
  have hsmall₁ : meanCoefficient 1 * e i < ε := by norm_num [meanCoefficient]; linarith
  refine ⟨i,?_⟩
  filter_upwards [(hBad i 1 (by decide) (by decide)).eventually_lt_const hsmall₁,
      (hBad i m hm₁ hm₅).eventually_lt_const hsmall'] with X hX hX'
  exact ⟨(weightedError_le_bad F h W U bad hpoint i 1 X).trans hX.le,
    (weightedError_le_bad F h W U bad hpoint i m X).trans hX'.le⟩

end BadEvents

/-- A full matching tail bound follows from an exceptional event with a
vanishing unweighted limiting probability, in the order X then Y. -/
theorem subgroup_tail_of_bad {I : Type} (Γ : I → FiniteTwistGroup K)
    (error : I → ℝ → ℝ) (e : I → ℝ)
    (herror : ∀ i, Tendsto (error i) atTop (𝓝 (e i)))
    (hbound : ∀ i, ∀ᶠ X in atTop,
      matched F h X ≤ weightAverage F h (subgroupWeight F h (Γ i)) X + error i X)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ i, e i < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ Γ : FiniteTwistGroup K, ∀ᶠ X in atTop,
      matched F h X ≤ weightAverage F h (subgroupWeight F h Γ) X + ε := by
  intro ε hε
  obtain ⟨i,hi⟩ := hsmall ε hε
  refine ⟨Γ i,?_⟩
  filter_upwards [hbound i,(herror i).eventually_lt_const hi] with X hX hX'
  linarith

end SelmerRank
