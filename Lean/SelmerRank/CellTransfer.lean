import SelmerRank.MatchingLimit

/-! H §§5–6. Lower counts on disjoint regular cells suffice. Neither
uniformity in the cell nor an empirical estimate for its complement is
required. The empirical sample can contain points outside every cell. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] {F : Family K} {h : FiniteCutoffs F}
  {I : Type}

structure SampleCells (K : Type) [Field K] (I : Type) where
  inside : I → ℝ → IsoClass K → Prop
  unique : ∀ {i j X E}, inside i X E → inside j X E → i = j
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : HasSum mass 1

namespace SampleCells

variable (P : SampleCells K I)

/-- The denominator is always the full conductor sample. One may count a
smaller region in each cell, with a cutoff chosen separately for that cell. -/
def LowerCounts (F : Family K) (h : FiniteCutoffs F) (u : IsoClass K → ℝ) (σ : ℝ) : Prop :=
  ∀ i, ∃ a : ℝ → ℝ, Tendsto a atTop (𝓝 (σ * P.mass i)) ∧
    ∀ᶠ X in atTop, a X ≤ mean (sample F h X) (fun E => ind (P.inside i X E) * u E)

def expectation (w : I → ℝ) : ℝ := ∑' i, w i * P.mass i

omit [NumberField K] in
theorem hasSum_weight (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    HasSum (fun i => w i * P.mass i) (P.expectation w) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i).1 (P.nonneg i))
    (fun i => mul_le_of_le_one_left (P.nonneg i) (hw i).2) P.total.summable

private theorem finite_lower {u : IsoClass K → ℝ} {σ : ℝ}
    (hu : ∀ E, 0 ≤ u E) (hl : P.LowerCounts F h u σ)
    (s : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (W : ℝ → IsoClass K → ℝ) (hW : ∀ X E, E ∈ sample F h X → 0 ≤ W X E)
    (he : ∀ i ∈ s, ∀ X, 0 < X → ∀ E ∈ sample F h X, P.inside i X E → w i ≤ W X E)
    {r : ℝ} (hr : r < σ * ∑ i ∈ s, w i * P.mass i) :
    ∀ᶠ X in atTop, r < mean (sample F h X) (fun E => W X E * u E) := by
  choose a ha hb using hl
  have ht : Tendsto (fun X => ∑ i ∈ s, w i * a i X) atTop
      (𝓝 (σ * ∑ i ∈ s, w i * P.mass i)) := by
    rw [Finset.mul_sum]
    simp_rw [mul_left_comm σ]
    exact tendsto_finsetSum s (fun i _ => (ha i).const_mul (w i))
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually_const_lt hr,
    (eventually_all_finset s).mpr (fun i _ => hb i)] with X hX hlt hbound
  apply hlt.trans_le
  calc
    _ ≤ ∑ i ∈ s, w i * mean (sample F h X) (fun E => ind (P.inside i X E) * u E) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hbound i hi) (hw i)
    _ = mean (sample F h X) (fun E => ∑ i ∈ s, w i * (ind (P.inside i X E) * u E)) := by
      simp only [mean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply mean_mono
      intro E hE
      by_cases hx : ∃ i ∈ s, P.inside i X E
      · obtain ⟨i,hi,he'⟩ := hx
        rw [Finset.sum_eq_single_of_mem i hi (by
          intro j _ hji
          have hn : ¬ P.inside j X E := fun hj => hji (P.unique hj he')
          simp [ind, hn])]
        simpa [ind,he'] using mul_le_mul_of_nonneg_right (he i hi X hX E hE he') (hu E)
      · push Not at hx
        rw [Finset.sum_eq_zero (fun i hi => by simp [ind,hx i hi])]
        exact mul_nonneg (hW X E hE) (hu E)

private theorem lower {u : IsoClass K → ℝ} {σ : ℝ}
    (hu : ∀ E, 0 ≤ u E) (hl : P.LowerCounts F h u σ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {z : ℝ}
    (hz : HasSum (fun i => w i * P.mass i) z)
    (W : ℝ → IsoClass K → ℝ) (hW : ∀ X E, E ∈ sample F h X → 0 ≤ W X E)
    (he : ∀ i X, 0 < X → ∀ E ∈ sample F h X, P.inside i X E → w i = W X E)
    {r : ℝ} (hr : r < σ * z) :
    ∀ᶠ X in atTop, r < mean (sample F h X) (fun E => W X E * u E) := by
  have ht : Tendsto (fun s : Finset I => σ * ∑ i ∈ s, w i * P.mass i) atTop (𝓝 (σ*z)) :=
    hz.const_mul σ
  obtain ⟨s,hs⟩ := (ht.eventually_const_lt hr).exists
  exact P.finite_lower hu hl s w hw W hW
    (fun i _ X hX E hE h' => (he i X hX E hE h').le) hs

/-- H, eq:transfer for a test constant on each cell. Apply the same
lower estimate to 1-W, using convergence of the total weight only. -/
theorem transfer {u : IsoClass K → ℝ} {σ : ℝ}
    (hu : ∀ E, 0 ≤ u E) (hl : P.LowerCounts F h u σ)
    (ht : Tendsto (avg F h u) atTop (𝓝 σ))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (W : ℝ → IsoClass K → ℝ) (hW : ∀ X E, E ∈ sample F h X → 0 ≤ W X E ∧ W X E ≤ 1)
    (he : ∀ i X, 0 < X → ∀ E ∈ sample F h X, P.inside i X E → w i = W X E) :
    Tendsto (weightAverage F h (fun X E => W X E * u E)) atTop (𝓝 (σ * P.expectation w)) := by
  have hz := P.hasSum_weight w hw
  refine tendsto_order.mpr ⟨fun _ hr =>
    P.lower hu hl w (fun i => (hw i).1) hz W (fun X E hE => (hW X E hE).1) he hr, ?_⟩
  intro r hr
  have hz' : HasSum (fun i => (1-w i)*P.mass i) (1-P.expectation w) := by
    simpa only [sub_mul,one_mul] using P.total.sub hz
  let ε := (r-σ*P.expectation w)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlow := P.lower hu hl (fun i => 1-w i) (fun i => sub_nonneg.mpr (hw i).2) hz'
    (fun X E => 1-W X E) (fun X E hE => sub_nonneg.mpr (hW X E hE).2)
    (fun i X hX E hE h' => by rw [he i X hX E hE h'])
    (sub_lt_self _ hε)
  filter_upwards [hlow, ht.eventually_lt_const (lt_add_of_pos_right _ hε)] with X h₁ h₂
  simp only [sub_mul,one_mul,mean_sub] at h₁
  change mean (sample F h X) u < _ at h₂
  unfold weightAverage
  dsimp [ε] at *
  linarith only [h₁,h₂]

/-- Only one family of cells needs to control the missing twists.
Each fixed cell has T bounded below and D₊ bounded above. -/
theorem matching_tail (hne : Populated F h) (hl : P.LowerCounts F h (fun _ => 1) 1)
    (D : TwistConductorData F) (hf : SquareSelmerFiniteness K)
    (hsafe : ∀ i, ∀ᶠ Y : ℕ in atTop, ∀ X, 0 < X → ∀ E ∈ sample F h X, P.inside i X E →
      regularClass E = true ∧ ¬ smallConductorEvent F D Y X E) :
    ∀ ε : ℝ, 0 < ε → ∃ Γ : FiniteTwistGroup K, ∀ᶠ X in atTop,
      matched F h X ≤ weightAverage F h (subgroupWeight F h Γ) X + ε := by
  intro ε hε
  have ht : Tendsto (fun s : Finset I => ∑ i ∈ s, P.mass i) atTop (𝓝 1) := P.total
  obtain ⟨s,hs⟩ := (ht.eventually_const_lt (sub_lt_self _ hε)).exists
  obtain ⟨Y,hY,hgood⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((eventually_all_finset s).mpr (fun i _ => hsafe i))).exists
  let Γ := smallTwistGroup K hf Y
  let W := fun X E => ind (outsideSubgroupEvent F h Γ X E)
  have hh := P.finite_lower (fun _ => zero_le_one) hl s (fun _ => 1) (fun _ => zero_le_one)
    (fun X E => 1-W X E) (fun _ _ _ => sub_nonneg.mpr (ind_bounds _).2) (by
      intro i hi X hX E hE hcell
      obtain ⟨hreg,hnot⟩ := hgood i hi X hX E hE hcell
      have he : ¬ outsideSubgroupEvent F h Γ X E := fun hbad =>
        hnot (outsideSubgroupEvent_imp_small_conductor F h D hf Y hY hX E hE hreg hbad)
      simp [W,ind,he]) (r := 1-ε) (by simpa using hs)
  refine ⟨Γ,?_⟩
  filter_upwards [hh,hne] with X hX hne'
  simp only [mul_one,mean_sub,mean_const _ hne'] at hX
  apply (matched_le_subgroup_add_bad F h Γ X).trans
  exact add_le_add le_rfl (by change mean (sample F h X) (W X) ≤ ε; linarith)

end SampleCells
end SelmerRank
