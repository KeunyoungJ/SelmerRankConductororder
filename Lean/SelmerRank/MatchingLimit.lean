import SelmerRank.TwistCost
import SelmerRank.MordellWeil
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical ENNReal

namespace SelmerRank

/-- The probability of the small-conductor event tends to zero under any
finite law with T positive almost everywhere and a finite nonnegative D.
For the radial and finite-place factors see `conductorFiniteLaw_small_event`. -/
theorem small_conductor_probability_tendsto {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T D : Ω → ℝ)
    (hT : Measurable T) (hD : Measurable D) (hD0 : ∀ x, 0 ≤ D x)
    (hpos : ∀ᵐ x ∂μ, 0 < T x) :
    Tendsto (fun Y : ℕ => (μ {x | T x < D x / ((Y : ℝ)+1)}).toReal) atTop (𝓝 0) := by
  let s : ℕ → Set Ω := fun Y => {x | T x < D x / ((Y : ℝ)+1)}
  have hm (Y : ℕ) : MeasurableSet (s Y) :=
    measurableSet_lt hT (hD.div_const _)
  have ha : Antitone s := by
    intro Y Z hYZ x hx
    change T x < D x / ((Y : ℝ)+1)
    change T x < D x / ((Z : ℝ)+1) at hx
    apply lt_of_lt_of_le hx
    exact div_le_div_of_nonneg_left (hD0 x) (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hYZ)
  have hi : μ (⋂ Y, s Y) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hpos)
    intro x hx htx
    obtain ⟨Y,hY⟩ := exists_nat_gt (D x / T x)
    have hxin := Set.mem_iInter.mp hx Y
    have hY' : D x < ((Y : ℝ)+1)*T x := by
      have hh := (div_lt_iff₀ htx).mp hY
      nlinarith
    have hx' : T x * ((Y : ℝ)+1) < D x :=
      (lt_div_iff₀ (by positivity)).mp hxin
    linarith
  have hl := tendsto_measure_iInter_atTop (μ := μ)
    (fun Y => (hm Y).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  rw [hi] at hl
  exact (by simpa [Function.comp_def,s] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl)

variable {K : Type} [Field K] [NumberField K] (F : Family K) (h : FiniteCutoffs F)

/-- The three facts needed from the unweighted conductor distribution. -/
structure MatchingData where
  κ : FiniteTwistGroup K → ℝ
  limit : ∀ Γ, Tendsto (weightAverage F h (subgroupWeight F h Γ)) atTop (𝓝 (κ Γ))
  positive : ∃ Γ, 0 < κ Γ
  tail : ∀ ε : ℝ, 0 < ε → ∃ Γ, ∀ᶠ X in atTop,
    matched F h X ≤ weightAverage F h (subgroupWeight F h Γ) X + ε

/-- Supply positivity and a tail bound for passage from finite subgroups to full twist orbits. -/
def matchingData_of_local_distribution
    (κ : FiniteTwistGroup K → ℝ)
    (hb : ∀ Γ, Tendsto (weightAverage F h (subgroupWeight F h Γ)) atTop (𝓝 (κ Γ)))
    (Γ₀ : FiniteTwistGroup K) (d : Γ₀.val) (p : ℝ) (hp : 0 < p)
    (hEvent : Tendsto (weightAverage F h (fun X E => ind (oppositeTwistEvent F h Γ₀ d X E)))
      atTop (𝓝 p))
    (D : TwistConductorData F) (hfin : SquareSelmerFiniteness K)
    (e : ℕ → ℝ)
    (hAxes : Tendsto (weightAverage F h (fun _ E => ind (regularClass E = false))) atTop (𝓝 0))
    (hsmallEvent : ∀ Y, Tendsto
      (weightAverage F h (fun X E => ind (smallConductorEvent F D (Y+1) X E)))
      atTop (𝓝 (e Y)))
    (he : Tendsto e atTop (𝓝 0)) : MatchingData F h where
  κ := κ
  limit := hb
  positive := ⟨Γ₀,positive_mass_of_opposite_event F h Γ₀ d (κ Γ₀) p hp (hb Γ₀) hEvent⟩
  tail := by
    apply subgroup_tail_of_bad F h (fun Y : ℕ => smallTwistGroup K hfin (Y+1))
      (fun Y => missingTwistError F h D (Y+1)) e
    · intro Y
      simpa [missingTwistError, Pi.add_def] using hAxes.add (hsmallEvent Y)
    · intro Y
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      exact (matched_le_subgroup_add_bad F h _ X).trans
        (add_le_add_right (missingTwistError_bound F h D hfin (Y+1) (by omega) hX) _)
    · intro ε hε
      obtain ⟨Y,hY⟩ := eventually_atTop.mp (he.eventually_lt_const hε)
      exact ⟨Y,hY Y le_rfl⟩

theorem matching_positive_limit (M : MatchingData F h) (hne : Populated F h) :
    Tendsto (matched F h) atTop (𝓝 (sSup (Set.range M.κ))) ∧
      0 < sSup (Set.range M.κ) :=
  matchingLimit _ _ _ M.limit
    (fun Γ => partitionWeight_limit_le_one F h (twistPartition Γ.val) (M.κ Γ) hne (M.limit Γ))
    M.positive (fun Γ => Eventually.of_forall (partitionWeight_le_matched F h (twistPartition Γ.val)))
    M.tail

/-- The rank bound with absolute parity uses the unweighted matching law, the two
5-Selmer averages and the pointwise rank/parity conditions. -/
theorem rankGoal_of_five_limits (M : MatchingData F h) (hne : Populated F h)
    (hq : Tendsto (selmerAverage F h 5) atTop (𝓝 6))
    (hs : ∀ E, (5 : ℝ) ^ F.rank E ≤ selmerSize F 5 E)
    (ht : ∀ Γ, Tendsto (weightedSelmer F h (subgroupWeight F h Γ) 5) atTop
      (𝓝 (6 * M.κ Γ)))
    (hp : ∀ E, F.negative E = decide (F.rank E % 2 = 1)) : RankGoal F :=
  rankGoal_of_partitions F h (fun Γ : FiniteTwistGroup K => twistPartition Γ.val)
    M.κ hne hq hs M.limit ht M.positive M.tail
    (fun Γ => absolute_relativeParity F Γ.val hp)

/-- The rank bound without Sha finiteness uses the mixed 4-minus-2 moment, together with
the 5-Selmer moments and the two corank parity conditions. -/
theorem rankWithoutShaGoal_of_mixed_limits
    (M : MatchingData F h) (hne : Populated F h)
    (hq : Tendsto (selmerAverage F h 5) atTop (𝓝 6))
    (hs : ∀ E, (5 : ℝ)^F.rank E ≤ selmerSize F 5 E)
    (hd : ∀ Γ, Tendsto (weightedDifference F h (subgroupWeight F h Γ)) atTop
      (𝓝 (4 * M.κ Γ)))
    (ht : NumberField.IsTotallyReal K → ∀ Γ,
      Tendsto (weightedSelmer F h (subgroupWeight F h Γ) 5) atTop (𝓝 (6 * M.κ Γ)))
    (m2 u5 : IsoClass K → ℕ)
    (hm2 : ∀ E, F.rank E ≤ m2 E)
    (hD : ∀ E, (4 : ℝ)^(m2 E)-2^(m2 E) ≤ selmerSize F 4 E-selmerSize F 2 E)
    (hp2 : ∀ Γ : FiniteTwistGroup K, RelativeParity F (twistPartition Γ.val) m2)
    (hu5 : NumberField.IsTotallyReal K → ∀ E, F.rank E ≤ u5 E)
    (hs5 : NumberField.IsTotallyReal K → ∀ E, (5 : ℝ)^(u5 E) ≤ selmerSize F 5 E)
    (hp5 : NumberField.IsTotallyReal K → ∀ Γ : FiniteTwistGroup K,
      RelativeParity F (twistPartition Γ.val) u5) :
    RankWithoutShaGoal F := by
  apply rankWithoutShaGoal_of_finite F h hne (rankAvg_bounded F h hq hs hne)
    (fun Γ => weightAverage F h (subgroupWeight F h Γ)) M.κ M.limit
    (fun Γ => partitionWeight_limit_le_one F h (twistPartition Γ.val) (M.κ Γ) hne (M.limit Γ))
    M.positive (fun Γ => Eventually.of_forall (partitionWeight_le_matched F h (twistPartition Γ.val))) M.tail
  intro Γ
  obtain ⟨hr,hz⟩ := mixedLimits F h _ (M.κ Γ) hne
    (fun X E _ => partitionWeight_bounds F h (twistPartition Γ.val) X E) (M.limit Γ) hq
    (hd Γ) m2 hm2 hs hD (Eventually.of_forall (partitionParity F h (twistPartition Γ.val) m2 (hp2 Γ)))
  refine ⟨hr,hz,?_⟩
  intro hreal
  exact fiveLimits F h _ (M.κ Γ) hne
    (fun X E _ => partitionWeight_bounds F h (twistPartition Γ.val) X E) (M.limit Γ) hq
    (ht hreal Γ) u5 (hu5 hreal) (hs5 hreal)
    (Eventually.of_forall (partitionParity F h (twistPartition Γ.val) u5 (hp5 hreal Γ)))

end SelmerRank
