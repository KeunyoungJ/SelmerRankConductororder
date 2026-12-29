import SelmerRank.OneSidedShell
import SelmerRank.HigherSeriesCells

/-! The one-sided rank argument needs the convergent marked series
for regular samples and their cell lower counts. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
noncomputable section
open Filter Asymptotics NumberField
open scoped Topology Classical NumberField

namespace SelmerRank.OneSidedRank
variable {K : Type} [Field K] [NumberField K]


section Actual
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs_series hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem relativeRank_series (hq : Upper (selmerAverage F₀ h₀ 5) 6)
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
  obtain ⟨hne,h1⟩ := actualCells_unweighted_series R H hBW hA hR hP h₀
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

section Transfer
variable (hC : LocalConductorInput K)
    (hA : MarkedSeriesConvergence K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative
local notation "h₀" => actualFiniteCutoffs_series hA hC negative

include hred hI hf in
theorem full_series {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1) (hu : RawUpper hC m U) :
    ∃ d : ℝ, 0 < d ∧ ∃ g : ℝ → ℝ,
      (∀ X, ∑ E ∈ sample F₀ h₀ X, testedIncrement F₀ m m U X E ≤ g X) ∧
      g =O[atTop] fun X : ℝ => X^(5/6-d) := by
  let W := actualConductorData hC
  let F := W.family negative
  let f := testedIncrement F m m U
  have hS := shell_of_raw hC hred hI C hf negative h₀ hm hm' U hU hu
  have hw (X : ℝ) (E : IsoClass K) : |f X E| ≤ |selmerIncrement F m E - m| := by
    rw [show f X E = U X E * (selmerIncrement F m E - m) from rfl,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hU X E)
  obtain ⟨γ,d,hγ,hγ',hd,he⟩ := moving F h₀ hS ((496:ℝ)^Module.finrank ℚ K)
    (by positivity) (conductor_le_height hC) _ hw
  let ε := γ/48
  have hε : 0 < ε := by positivity
  obtain ⟨B,hB,hb⟩ := (actualUniformSelmer_bounds_of_local_inertia W negative C hf
    (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).2 ε hε
  have hhigh := testedIncrement_tail F (selmerPointFamily_one _ _) hm hm' hU
    (fun X => highSample F h₀ correctedHeight X (X^(1+γ)))
    (g:=fun X : ℝ => X^(5/6-γ/6+2*ε))
    (fun j hj hj' => weighted_high_isBigO F h₀ correctedHeight
      (fun E => zero_le_one.trans (correctedHeight_one_le E)) W.candidateNorm_pos hε.le hB j
      (hb j hj hj') (actualHeightMoment_series hA hC negative (by linarith)))
  have haxis := testedIncrement_tail F (selmerPointFamily_one _ _) hm hm' hU (axisSample F h₀)
    (g:=fun X : ℝ => X^(1/2+2*ε))
    (fun j hj hj' => weighted_axes_isBigO F h₀ hε.le hB j (hb j hj hj')
      (axisSample_isBigO_of_summable F h₀ (by linarith) W.candidateNorm_pos
        (W.axisMoment_summable negative powerSelmerFiniteness_proved (by linarith))))
  let δ := min d (γ/12)
  have hδ : δ ≤ γ/12 := min_le_right _ _
  have hδ' : δ ≤ d := min_le_left _ _
  have hm0 := he.trans (power_isBigO (show 5/6-d ≤ 5/6-δ by linarith))
  have hh := hhigh.trans (power_isBigO (show 5/6-γ/6+2*ε ≤ 5/6-δ by unfold ε; linarith))
  have hx := haxis.trans (power_isBigO (show 1/2+2*ε ≤ 5/6-δ by unfold ε; linarith))
  refine ⟨δ,lt_min hd (by positivity),_,?_,(hm0.add hh).add hx⟩
  intro X
  rw [sum_split_height F h₀ correctedHeight _ X (X^(1+γ))]
  exact add_le_add (add_le_add (le_max_left _ _) le_rfl) le_rfl

end Transfer

section Moment
variable (hC : LocalConductorInput K)
    (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative
local notation "h₀" => actualFiniteCutoffs_series hA hC negative

include hBW hS hP hred hI hf in
theorem upperMoment_series {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1) (hu : RawUpper hC m U)
    (μ σ : ℝ) (u : IsoClass K → ℝ)
    (ht : Tendsto (weightAverage F₀ h₀ U) atTop (𝓝 μ))
    (he : ∀ E, u E-σ = selmerIncrement F₀ m E - m) :
    Upper (weightAverage F₀ h₀ (fun X E => U X E * u E)) (σ * μ) := by
  obtain ⟨d,hd,g,hg,ho⟩ := full_series hC hA hred hI C hf negative hm hm' U hU hu
  obtain ⟨a,ha,hden⟩ := actualUnweightedDenominator_series hBW hA
    hC hS hP negative h₀
  have hnum : CountEstimate g (centralCountConstant hC) d 0 := by
    simpa [CountEstimate] using ho
  have hh := ratio_error (centralCountConstant_positive hC hS) (lt_min ha hd)
    (hden.weaken (min_le_left _ _)) (hnum.weaken (min_le_right _ _))
  simp only [sub_zero] at hh
  have ht' := (PowerZero.tendsto ⟨_,lt_min ha hd,hh⟩).add (ht.const_mul σ)
  rw [zero_add] at ht'
  intro r hr
  filter_upwards [ht'.eventually_lt_const hr] with X hX
  apply lt_of_le_of_lt _ hX
  have he' : (fun E => U X E * u E) =
      fun E => testedIncrement F₀ m m U X E + σ*U X E := by
    funext E
    rw [testedIncrement,←he]
    ring
  change mean (sample F₀ h₀ X) (fun E => U X E * u E) ≤ _
  rw [he',mean_add,mean_mul]
  exact add_le_add (div_le_div_of_nonneg_right (hg X) (by positivity)) le_rfl

end Moment

section Actual
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs_series hA hC (rootNegative R)


include hBW hA hR hP hred hI hf hGood hKT in
theorem relativeRank_of_shells_series (hq : RawUpper hC 5 (fun _ _ => 1))
    (h4 : ¬NumberField.IsTotallyReal K → CellsRawUpper R H 4)
    (h5 : NumberField.IsTotallyReal K → CellsRawUpper R H 5)
    (hKTall : KramerTunnellNonsquare R)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal F₀ := by
  obtain ⟨hne,h1⟩ := actualCells_unweighted_series R H hBW hA hR hP h₀
  have ht : Tendsto (weightAverage F₀ h₀ (fun _ _ => 1)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hne] with X hX
    exact (mean_const _ hX 1).symm
  have h5' (E : IsoClass K) : selmerSize F₀ 5 E - 6 = selmerIncrement F₀ 5 E - (5:ℕ) := by
    norm_num [selmerIncrement]
    ring
  have hu := fun {m : ℕ} => upperMoment_series hC hBW hA (localRootStability_conductor R hR) hP
    hred hI C hf (rootNegative R) (m:=m)
  refine relativeRank_series R H hBW hA hR hP hred hI C hf hGood hKT ?_ ?_ ?_ hKTall hK hGM
  · have hh := hu (m:=5) (by decide) (by decide) (fun _ _ => 1) (by norm_num) hq
      1 6 (selmerSize F₀ 5) ht h5'
    simp only [one_mul,mul_one] at hh
    exact hh
  · intro hn G i
    exact hu (m:=4) (by decide) (by decide) _ (fun _ _ => by unfold ind; split <;> norm_num)
      (h4 hn G i) _ 4 _ (cellLimit _ hne (h1 G) i) (fun _ => by norm_num [selmerIncrement])
  · intro ht' G i
    exact hu (m:=5) (by decide) (by decide) _ (fun _ _ => by unfold ind; split <;> norm_num)
      (h5 ht' G i) _ 6 _ (cellLimit _ hne (h1 G) i) h5'

end Actual

end SelmerRank.OneSidedRank
