import SelmerRank.ActualMultiplicationCorankRank

/-! One-sided estimates for rank bounds without Sha finiteness.
The positive part of a deficit has the right sign for a lower estimate
on selected cells, even if the untruncated Selmer sizes have large tails. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
noncomputable section
open Filter
open scoped Topology Classical NumberField

namespace SelmerRank.OneSidedRank

/-- Upper estimate without assuming convergence or any rate. -/
def Upper (f : ℝ → ℝ) (a : ℝ) : Prop := ∀ b, a < b → ∀ᶠ X in atTop, f X < b

theorem Upper.majorant {f : ℝ → ℝ} {a : ℝ} (h : Upper f a) :
    Tendsto (fun X => max a (f X)) atTop (𝓝 a) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    exact Eventually.of_forall fun X => hr.trans_le (le_max_left _ _)
  · intro r hr
    filter_upwards [h r hr] with X hx
    exact max_lt hr hx

section Pointwise

def Bounds (r n : ℕ) (s d a b : ℝ) : Prop :=
  (r : ℝ) ≤ (s+15)/20 + 2*parity n/3 - a*d ∧
  b*d - 5*parity n/6 ≤ ind (r = 0)

theorem zeroLower (r n : ℕ) (hr : r ≤ n) :
    1 - parity n - ind (2 ≤ n) ≤ ind (r = 0) := by
  rcases Nat.eq_zero_or_pos r with h|h
  · rw [show ind (r = 0) = 1 by simp [ind,h]]
    have hp : 0 ≤ parity n := by unfold parity; positivity
    linarith [(ind_bounds (2 ≤ n)).1]
  by_cases h₂ : 2 ≤ n
  · rw [show ind (2 ≤ n) = 1 by simp [ind,h₂]]
    have hp : 0 ≤ parity n := by unfold parity; positivity
    linarith [(ind_bounds (r = 0)).1]
  have hn : n = 1 := by omega
  simp [parity,ind,hn,h.ne']

theorem clipped {r n : ℕ} {s d a b : ℝ} (hs : (5:ℝ)^r ≤ s) (h : Bounds r n s d a b) :
    Bounds r n s (max d 0) a b := by
  rcases le_total 0 d with hd|hd
  · rwa [max_eq_left hd]
  rw [max_eq_right hd]
  have hp : 0 ≤ parity n := by unfold parity; positivity
  have h5 := (fiveBounds r s hs).2.2.1
  have hz := (ind_bounds (r = 0)).1
  constructor <;> linarith

theorem four {r n : ℕ} {s D : ℝ} (hr : r ≤ n) (hs : (5:ℝ)^r ≤ s)
    (hD : (4:ℝ)^n - 2^n ≤ D) :
    Bounds r n s (max (12-D) 0) (1/15) (1/12) := by
  apply clipped hs
  obtain ⟨h1,h2⟩ := mixedBounds r n s D hr hs hD
  have hz := zeroLower r n hr
  constructor <;> linarith

theorem five {r n : ℕ} {s : ℝ} (hr : r ≤ n) (hs : (5:ℝ)^n ≤ s) :
    Bounds r n s (max (25-s) 0) (1/30) (1/24) := by
  apply clipped ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hr).trans hs)
  obtain ⟨h1,h2,_⟩ := fiveBounds n s hs
  have hz := zeroLower r n hr
  have hr' : (r:ℝ) ≤ n := by exact_mod_cast hr
  constructor <;> linarith

theorem weighted {r n : ℕ} {s d a b W : ℝ} (hs : (5:ℝ)^r ≤ s)
    (h : Bounds r n s d a b) (hw : 0 ≤ W ∧ W ≤ 1) :
    (r:ℝ) ≤ (s+15)/20 + 2*(W*parity n)/3 - a*(W*d) ∧
    b*(W*d) - 5*(W*parity n)/6 ≤ ind (r = 0) := by
  have hb : (r:ℝ) ≤ (s+15)/20 := by linarith [(fiveBounds r s hs).2.2.1]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 hw.1,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw.2)]
  · linarith only [mul_le_mul_of_nonneg_left h.2 hw.1,
      mul_nonneg (sub_nonneg.mpr hw.2) (ind_bounds (r = 0)).1]

end Pointwise

theorem average {ι : Type} (S : Finset ι) (r n : ι → ℕ) (s d W : ι → ℝ)
    (a b : ℝ) (hne : S.Nonempty) (hw : ∀ x ∈ S, 0 ≤ W x ∧ W x ≤ 1)
    (hpar : mean S (fun x => W x * parity (n x)) = mean S W / 2)
    (hs : ∀ x, (5:ℝ)^(r x) ≤ s x)
    (h : ∀ x, Bounds (r x) (n x) (s x) (d x) a b) :
    mean S (fun x => (r x : ℝ)) ≤
      (mean S s+15)/20 + mean S W/3 - a*mean S (fun x => W x*d x) ∧
    b*mean S (fun x => W x*d x) - 5*mean S W/12 ≤ mean S (fun x => ind (r x = 0)) := by
  have hu := mean_mono S (fun x hx => (weighted (hs x) (h x) (hw x hx)).1)
  have hl := mean_mono S (fun x hx => (weighted (hs x) (h x) (hw x hx)).2)
  simp only [mean_div,mean_mul,mean_add,mean_sub,mean_const _ hne,hpar] at hu hl
  constructor <;> linarith

def Lower (f : ℝ → ℝ) (a : ℝ) : Prop := ∀ b, b < a → ∀ᶠ X in atTop, b < f X

theorem Lower.minorant {f : ℝ → ℝ} {a : ℝ} (h : Lower f a) :
    Tendsto (fun X => min a (f X)) atTop (𝓝 a) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    filter_upwards [h r hr] with X hx
    exact lt_min hr hx
  · intro r hr
    exact Eventually.of_forall fun X => (min_le_left _ _).trans_lt hr

variable {K : Type} [Field K] [NumberField K] (F : Family K) (h : FiniteCutoffs F)

theorem rank_bounded (hq : Upper (selmerAverage F h 5) 6)
    (hs : ∀ E, (5 : ℝ)^(F.rank E) ≤ selmerSize F 5 E)
    (hne : Populated F h) : IsBoundedUnder (· ≤ ·) atTop (rankAvg F h) := by
  refine ⟨2, ?_⟩
  change ∀ᶠ X in atTop, rankAvg F h X ≤ 2
  filter_upwards [hq 7 (by norm_num),hne] with X hqX hn
  have hm := mean_mono (sample F h X) (f:=fun E => (F.rank E:ℝ))
    (g:=fun E => (selmerSize F 5 E+15)/20)
    (fun E _ => by linarith [(fiveBounds (F.rank E) (selmerSize F 5 E) (hs E)).2.2.1])
  rw [mean_div, mean_add, mean_const _ hn] at hm
  change rankAvg F h X ≤ (selmerAverage F h 5 X+15)/20 at hm
  linarith

theorem limits (W : ℝ → IsoClass K → ℝ) (κ : ℝ)
    (hne : Populated F h) (hw : ∀ X E, E ∈ sample F h X → 0 ≤ W X E ∧ W X E ≤ 1)
    (hb : Tendsto (weightAverage F h W) atTop (𝓝 κ))
    (hq : Upper (selmerAverage F h 5) 6)
    (hs : ∀ E, (5 : ℝ)^(F.rank E) ≤ selmerSize F 5 E)
    (n : IsoClass K → ℕ) (d : IsoClass K → ℝ) (a b δ : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (hp : ∀ᶠ X in atTop, mean (sample F h X) (fun E => W X E * parity (n E)) =
      weightAverage F h W X / 2)
    (hd : Lower (weightAverage F h (fun X E => W X E * d E)) (δ*κ))
    (hu : ∀ E, Bounds (F.rank E) (n E) (selmerSize F 5 E) (d E) a b) :
    limsup (rankAvg F h) atTop ≤ 21/20 - (a*δ-1/3)*κ ∧
      (b*δ-5/12)*κ ≤ liminf (prob F h (· = 0)) atTop := by
  have hx := (((hq.majorant.add_const 15).div_const 20).add
    (hb.div_const 3)).sub (hd.minorant.const_mul a)
  have hy := (hd.minorant.const_mul b).sub ((hb.const_mul 5).div_const 12)
  rw [show (6+15)/20 + κ/3 - a*(δ*κ) = 21/20 - (a*δ-1/3)*κ by ring] at hx
  rw [show b*(δ*κ) - 5*κ/12 = (b*δ-5/12)*κ by ring] at hy
  constructor
  · rw [←hx.limsup_eq]
    apply limsup_le_limsup _ (rankAvg_bounded_below F h).isCoboundedUnder_le hx.isBoundedUnder_le
    filter_upwards [hne,hp] with X hX hP
    have hA := (average _ F.rank n (selmerSize F 5) d (W X) a b hX (hw X) hP hs hu).1
    refine hA.trans (sub_le_sub ?_ (mul_le_mul_of_nonneg_left (min_le_right _ _) ha))
    exact add_le_add_left (div_le_div_of_nonneg_right
      (add_le_add_left (le_max_right 6 (selmerAverage F h 5 X)) _) (by norm_num)) _
  · rw [←hy.liminf_eq]
    apply liminf_le_liminf _ hy.isBoundedUnder_ge (prob_bounded_above F h _).isCoboundedUnder_ge
    filter_upwards [hne,hp] with X hX hP
    have hA := (average _ F.rank n (selmerSize F 5) d (W X) a b hX (hw X) hP hs hu).2
    exact (sub_le_sub (mul_le_mul_of_nonneg_left (min_le_right _ _) hb') le_rfl).trans hA

section Cells
variable {I : Type} (P : SampleCells K I)

/-- An upper bound for the observed mass of each fixed cell. -/
def CellUpper (u : IsoClass K → ℝ) (σ : ℝ) : Prop :=
  ∀ i, Upper (weightAverage F h (fun X E => ind (P.inside i X E) * u E)) (σ * P.mass i)

/-- Upper estimates give lower estimates for the clipped deficit. -/
theorem deficitCells (h1 : P.LowerCounts F h (fun _ => 1) 1)
    {u : IsoClass K → ℝ} {σ C : ℝ} (hc : CellUpper F h P u σ) (hC : 0 ≤ C) :
    P.LowerCounts F h (fun E => max (C-u E) 0) (C-σ) := by
  intro i
  obtain ⟨f,hf,hle⟩ := h1 i
  rw [one_mul] at hf
  have ht := (hf.const_mul C).sub (hc i).majorant
  rw [←sub_mul] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [hle] with X hX
  apply (sub_le_sub (mul_le_mul_of_nonneg_left hX hC) (le_max_right _ _)).trans
  unfold weightAverage
  rw [←mean_mul,←mean_sub]
  apply mean_mono
  intro E _
  rw [mul_one,mul_comm C,←mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (ind_bounds _).1

/-- A lower bound passes through any nonnegative spatial weight that is
constant on each cell. No estimate for sizes outside the cells is needed. -/
theorem lowerWeighted {u : IsoClass K → ℝ} {σ : ℝ} (hu : ∀ E, 0 ≤ u E)
    (hl : P.LowerCounts F h u σ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (W : ℝ → IsoClass K → ℝ) (hW : ∀ X E, E ∈ sample F h X → 0 ≤ W X E)
    (he : ∀ i X, 0 < X → ∀ E ∈ sample F h X, P.inside i X E → w i = W X E) :
    Lower (weightAverage F h (fun X E => W X E * u E)) (σ * P.expectation w) := by
  intro r hr
  have ht : Tendsto (fun s : Finset I => σ * ∑ i ∈ s, w i * P.mass i) atTop
      (𝓝 (σ*P.expectation w)) := (P.hasSum_weight w hw).const_mul _
  obtain ⟨s,hs⟩ := (ht.eventually_const_lt hr).exists
  choose f hf hle using hl
  have hs' := tendsto_finsetSum s (fun i _ => (hf i).const_mul (w i))
  have hr' : r < ∑ i ∈ s, w i * (σ * P.mass i) := by
    simpa only [Finset.mul_sum, mul_left_comm σ] using hs
  filter_upwards [eventually_gt_atTop (0:ℝ),hs'.eventually_const_lt hr',
    (eventually_all_finset s).mpr (fun i _ => hle i)] with X hX hlt hcell
  refine hlt.trans_le ((Finset.sum_le_sum (s:=s) fun i hi =>
    mul_le_mul_of_nonneg_left (hcell i hi) (hw i).1).trans ?_)
  have hm : (∑ i ∈ s, w i * mean (sample F h X) (fun E => ind (P.inside i X E)*u E)) =
      mean (sample F h X) (fun E => (∑ i ∈ s, w i * ind (P.inside i X E))*u E) := by
    simp only [Finset.sum_mul,mul_assoc,mean,←mul_div_assoc,←Finset.sum_div,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hm]
  apply mean_mono
  intro E hE
  apply mul_le_mul_of_nonneg_right _ (hu E)
  by_cases hi : ∃ i ∈ s, P.inside i X E
  · obtain ⟨i,hi,hin⟩ := hi
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [ind,hin,he i X hX E hE hin]
    · intro j _ hji
      have hn : ¬P.inside j X E := fun h => hji (P.unique h hin)
      simp [ind,hn]
  push Not at hi
  rw [Finset.sum_eq_zero (fun i hi' => by simp [ind,hi i hi'])]
  exact hW X E hE

end Cells

section Rank
variable {hC : LocalConductorInput K} {R : LocalRootNumberInput hC} {H : HilbertInput K}
    {h : FiniteCutoffs (rootFamily R)} {J : Type} {Γ : FiniteTwistGroup K}

theorem weightedDeficit (P : TwistCells R H Γ J)
    (h1 : P.LowerCounts (rootFamily R) h (fun _ => 1) 1)
    {u : IsoClass K → ℝ} {σ C : ℝ}
    (hc : CellUpper (rootFamily R) h P.toSampleCells u σ) (hC : 0 ≤ C) :
    Lower (weightAverage (rootFamily R) h
      (fun X E => subgroupWeight (rootFamily R) h Γ X E * max (C-u E) 0)) ((C-σ)*P.κ) := by
  apply lowerWeighted _ _ P.toSampleCells (fun E => le_max_right _ _)
    (deficitCells _ _ _ h1 hc hC) (fun i => flagWeight Γ (P.flags i))
    (fun i => flagWeight_bounds Γ (P.flags i)) (subgroupWeight (rootFamily R) h Γ)
    (fun X E _ => (partitionWeight_bounds _ _ (twistPartition Γ.val) X E).1)
  intro i X hX E _ hi
  obtain ⟨hr,hf⟩ := P.agrees i X hX E hi
  rw [classSubgroupWeight_test R H Γ h X hX,ite_eq_left hr,hf]

local notation "F₀" => rootFamily R

theorem from_cells {I : FiniteTwistGroup K → Type} (Q : ∀ G, TwistCells R H G (I G))
    (hne : Populated F₀ h) (h1 : ∀ G, (Q G).LowerCounts F₀ h (fun _ => 1) 1)
    (hp : ∃ G, 0 < (Q G).κ) (hq : Upper (selmerAverage F₀ h 5) 6)
    (h4 : ¬NumberField.IsTotallyReal K → ∀ G, CellUpper F₀ h (Q G).toSampleCells
      (fun E => selmerSize F₀ 4 E - selmerSize F₀ 2 E) 4)
    (h5 : NumberField.IsTotallyReal K → ∀ G, CellUpper F₀ h (Q G).toSampleCells
      (selmerSize F₀ 5) 6)
    (m₂ m₅ : IsoClass K → ℕ)
    (hr₂ : ∀ E, (rootFamily R).rank E ≤ m₂ E)
    (hd : ∀ E, (4:ℝ)^(m₂ E)-2^(m₂ E) ≤ selmerSize F₀ 4 E - selmerSize F₀ 2 E)
    (hp₂ : ∀ G : FiniteTwistGroup K, RelativeParity F₀ (twistPartition G.val) m₂)
    (hr₅ : ∀ E, (rootFamily R).rank E ≤ m₅ E)
    (hs₅ : ∀ E, (5:ℝ)^(m₅ E) ≤ selmerSize F₀ 5 E)
    (hp₅ : NumberField.IsTotallyReal K → ∀ G : FiniteTwistGroup K,
      RelativeParity F₀ (twistPartition G.val) m₅) : RankWithoutShaGoal F₀ := by
  have hs (E : IsoClass K) : (5:ℝ)^((rootFamily R).rank E) ≤ selmerSize F₀ 5 E :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (hr₅ E)).trans (hs₅ E)
  let M := TwistCells.matching Q hne h1 hp
  apply rankWithoutShaGoal_of_finite F₀ h hne (rank_bounded _ _ hq hs hne)
    (fun G => weightAverage F₀ h (subgroupWeight F₀ h G)) M.κ M.limit
    (fun G => partitionWeight_limit_le_one F₀ h (twistPartition G.val) (M.κ G) hne (M.limit G))
    M.positive (fun G => Eventually.of_forall
      (partitionWeight_le_matched F₀ h (twistPartition G.val))) M.tail
  intro G
  have hh := limits F₀ h (subgroupWeight F₀ h G) (Q G).κ hne
    (fun X E _ => partitionWeight_bounds F₀ h (twistPartition G.val) X E) (M.limit G) hq hs
  change CorankBounds F₀ h (Q G).κ
  by_cases hreal : NumberField.IsTotallyReal K
  · have hw := weightedDeficit (Q G) (h1 G) (h5 hreal G) (C:=25) (by norm_num)
    obtain ⟨hu,hz⟩ := hh m₅ _ (1/30) (1/24) (25-6) (by norm_num) (by norm_num)
      (Eventually.of_forall (partitionParity F₀ h (twistPartition G.val) m₅ (hp₅ hreal G)))
      hw (fun E => five (hr₅ E) (hs₅ E))
    have hk : 0 ≤ (Q G).κ :=
      tsum_nonneg fun i => mul_nonneg (flagWeight_bounds G ((Q G).flags i)).1 ((Q G).nonneg i)
    refine ⟨?_,?_,fun _ => ⟨?_,?_⟩⟩ <;> linarith
  · have hw := weightedDeficit (Q G) (h1 G) (h4 hreal G) (C:=12) (by norm_num)
    obtain ⟨hu,hz⟩ := hh m₂ _ (1/15) (1/12) (12-4) (by norm_num) (by norm_num)
      (Eventually.of_forall (partitionParity F₀ h (twistPartition G.val) m₂ (hp₂ G)))
      hw (fun E => four (hr₂ E) (hs E) (hd E))
    refine ⟨?_,?_,fun h => (hreal h).elim⟩ <;> linarith

end Rank

section Actual
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem relativeRank (hq : Upper (selmerAverage F₀ h₀ 5) 6)
    (h4 : ¬NumberField.IsTotallyReal K → ∀ G,
      CellUpper F₀ h₀ (actualTwistCells R H hR G).toSampleCells
        (fun E => selmerSize F₀ 4 E - selmerSize F₀ 2 E) 4)
    (h5 : NumberField.IsTotallyReal K → ∀ G,
      CellUpper F₀ h₀ (actualTwistCells R H hR G).toSampleCells (selmerSize F₀ 5) 6)
    (hKTall : KramerTunnellNonsquare R)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal F₀ := by
  have hMW := actualMordellWeil_withoutGeometricInput hC hred hI C hf
  have h₂ := @actualPrimaryCorankInput_withoutGeometricInput K _ _ hC hred hI C hf 2 ⟨by decide⟩ (by decide)
  have h₅ := @actualPrimaryCorankInput_withoutGeometricInput K _ _ hC hred hI C hf 5 ⟨by decide⟩ (by decide)
  obtain ⟨hne,h1⟩ := actualCells_unweighted R H hBW (fixedExtension_of_supportBound hA) hR hP h₀
  refine from_cells (fun G => actualTwistCells R H hR G) hne h1
    (actualTwistCells_positive R H hR hGood hKT) hq h4 h5 actualTwoCorank actualFiveCorank
    (@primary_corank_rank K _ _ 2 ⟨by decide⟩ _ h₂) ?_ ?_
    (@primary_corank_rank K _ _ 5 ⟨by decide⟩ _ h₅) ?_ ?_
  · intro E
    obtain ⟨A,B,ha,hb,h2,h4'⟩ := primary_corank_two_factors_actualMultiplication hMW
      (actualConductorData hC).candidateNorm (rootNegative R) actualTwoCorank h₂ E
    exact difference_of_kummer_sizes _ _ _ A B ha hb h2 h4'
  · exact relativeParity_of_norm_formula R H (KramerTunnellNonsquare.to_all R hKTall)
      actualTwoCorank (KramerCorankNonsquare.to_all _
        (actualKramerCorankNonsquare_of_extension_actualMultiplication hC hred hI C hf hK))
  · exact primary_corank_five_bound_actualMultiplication hMW (actualConductorData hC).candidateNorm
      (rootNegative R) actualFiveCorank h₅
  · intro ht G E E' _ _
    change _ ↔ rootNegative R E = rootNegative R E'
    rw [absParity_of_rootSign _ _ (hGM ht E),absParity_of_rootSign _ _ (hGM ht E')]
    have hm (e : IsoClass K) : actualFiveCorank e % 2 = 0 ∨ actualFiveCorank e % 2 = 1 := by omega
    rcases hm E with h|h <;> rcases hm E' with h'|h' <;> simp [parity,h,h']

end Actual

end SelmerRank.OneSidedRank
