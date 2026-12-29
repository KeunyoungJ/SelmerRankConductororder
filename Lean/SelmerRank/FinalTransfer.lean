import SelmerRank.TwistAction

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (F : Family K) (h : FiniteCutoffs F)

/-- For each fixed subgroup, the local tests and weighted discarded events have
explicit limiting values. These facts are obligations of cor:transfer and
lem:balanced in the manuscript. -/
theorem all_subgroup_limits
    (U : FiniteTwistGroup K → ℕ → ℝ → IsoClass K → ℝ)
    (bad : FiniteTwistGroup K → ℕ → ℝ → IsoClass K → Prop)
    (k e : FiniteTwistGroup K → ℕ → ℝ)
    (hS1 : ∀ E, selmerSize F 1 E = 1)
    (hTest : ∀ Γ L m, 1 ≤ m → m ≤ 5 →
      Tendsto (weightedSelmer F h (U Γ L) m) atTop (𝓝 (meanCoefficient m*k Γ L)))
    (hBad : ∀ Γ L m, 1 ≤ m → m ≤ 5 →
      Tendsto (weightedSelmer F h (badWeight (bad Γ) L) m) atTop (𝓝 (meanCoefficient m*e Γ L)))
    (hpoint : ∀ Γ L X E, E ∈ sample F h X →
      |subgroupWeight F h Γ X E-U Γ L X E| ≤ badWeight (bad Γ) L X E)
    (hsmall : ∀ Γ ε, 0 < ε → ∃ L, e Γ L < ε) :
    ∃ κ : FiniteTwistGroup K → ℝ,
      (∀ Γ, Tendsto (weightAverage F h (subgroupWeight F h Γ)) atTop (𝓝 (κ Γ))) ∧
      ∀ Γ m, 1 ≤ m → m ≤ 5 →
        Tendsto (weightedSelmer F h (subgroupWeight F h Γ) m) atTop (𝓝 (meanCoefficient m*κ Γ)) := by
  have hh Γ := balancedLimits_of_bad_events F h (subgroupWeight F h Γ) (U Γ) (bad Γ)
    (k Γ) (e Γ) hS1 (hTest Γ) (hBad Γ) (hpoint Γ) (hsmall Γ)
  choose κ hb hm using hh
  exact ⟨κ,hb,hm⟩

/-- The entire analytic-to-rank passage, including positivity and the full
twist-orbit limit. The pointwise arithmetic and local counting inputs remain
explicit. Both parity branches consume the same subgroup limits. -/
theorem rankGoals_of_local_limits
    (hg : MeanGoal F) (hne : Populated F h)
    (hs : ∀ E, (5 : ℝ)^(F.rank E) ≤ selmerSize F 5 E)
    (hbalanced : ∃ κ : FiniteTwistGroup K → ℝ,
      (∀ Γ, Tendsto (weightAverage F h (subgroupWeight F h Γ)) atTop (𝓝 (κ Γ))) ∧
      ∀ Γ m, 1 ≤ m → m ≤ 5 →
        Tendsto (weightedSelmer F h (subgroupWeight F h Γ) m) atTop (𝓝 (meanCoefficient m*κ Γ)))
    (Γ₀ : FiniteTwistGroup K) (d : Γ₀.val) (p : ℝ) (hp : 0 < p)
    (hEvent : Tendsto (weightAverage F h (fun X E => ind (oppositeTwistEvent F h Γ₀ d X E)))
      atTop (𝓝 p))
    (Γ : ℕ → FiniteTwistGroup K) (error : ℕ → ℝ → ℝ) (e : ℕ → ℝ)
    (herr : ∀ Y, Tendsto (error Y) atTop (𝓝 (e Y)))
    (hbound : ∀ Y, ∀ᶠ X in atTop,
      weightAverage F h (fun X E => ind (outsideSubgroupEvent F h (Γ Y) X E)) X ≤ error Y X)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ Y, e Y < ε) :
    ((∀ E, F.negative E = decide (F.rank E % 2 = 1)) → RankGoal F) ∧
    (∀ (m2 u5 : IsoClass K → ℕ),
      (∀ E, F.rank E ≤ m2 E) →
      (∀ E, (4 : ℝ)^(m2 E)-2^(m2 E) ≤ selmerSize F 4 E-selmerSize F 2 E) →
      (∀ Γ : FiniteTwistGroup K, RelativeParity F (twistPartition Γ.val) m2) →
      (NumberField.IsTotallyReal K → ∀ E, F.rank E ≤ u5 E) →
      (NumberField.IsTotallyReal K → ∀ E, (5 : ℝ)^(u5 E) ≤ selmerSize F 5 E) →
      (NumberField.IsTotallyReal K → ∀ Γ : FiniteTwistGroup K,
        RelativeParity F (twistPartition Γ.val) u5) →
      RankWithoutShaGoal F) := by
  obtain ⟨κ,hb,hm⟩ := hbalanced
  have hpos : ∃ Γ, 0 < κ Γ := ⟨Γ₀,positive_mass_of_opposite_event F h Γ₀ d (κ Γ₀) p hp (hb Γ₀) hEvent⟩
  have htail := subgroup_tail_of_bad F h Γ error e herr (fun Y =>
    (hbound Y).mono fun X hX => (matched_le_subgroup_add_bad F h (Γ Y) X).trans
      (add_le_add le_rfl hX)) hsmall
  have h5 (Γ : FiniteTwistGroup K) := hm Γ 5 (by decide) (by decide)
  have h2 (Γ : FiniteTwistGroup K) := hm Γ 2 (by decide) (by decide)
  have h4 (Γ : FiniteTwistGroup K) := hm Γ 4 (by decide) (by decide)
  exact ⟨rankGoal_of_subgroups F h κ hg hne hs hb h5 hpos htail,
    rankWithoutShaGoal_of_subgroups F h κ hg hne hs hb h5 hpos htail h2 h4⟩

end SelmerRank
