import SelmerRank.ShellComparison
import SelmerRank.ActualMatchingLimit

/-! H, eq:compare → eq:central and eq:transfer. Only the empirical
difference from a scalar multiple of the actual pair count is needed. -/

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Topology Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (F : Family K) (h : FiniteCutoffs F)

/-- Keep the height constant r independent of the test. -/
def testedIncrement (m : ℕ) (r : ℝ) (U : ℝ → IsoClass K → ℝ) (X : ℝ) (E : IsoClass K) : ℝ :=
  U X E * (selmerIncrement F m E - r)

/-- Needed for the main average at all four levels, for fixed cells
at level 5 in H, and at levels 4 and sometimes 5 in S. -/
def IncrementComparison (m : ℕ) (U : ℝ → IsoClass K → ℝ) : Prop :=
  ShellSaving F h (testedIncrement F m m U)

theorem testedIncrement_tail (h₁ : ∀ E, selmerSize F 1 E = 1)
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    {U : ℝ → IsoClass K → ℝ} (hU : ∀ X E, |U X E| ≤ 1)
    (T : ℝ → Finset (IsoClass K)) {g : ℝ → ℝ}
    (ht : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → (fun X => ∑ E ∈ T X, selmerSize F j E) =O[atTop] g) :
    (fun X => ∑ E ∈ T X, testedIncrement F m m U X E) =O[atTop] g := by
  let k : ℕ := if m = 4 then 2 else 1
  have hk : 1 ≤ k ∧ k ≤ 5 := by unfold k; split <;> decide
  refine (IsBigO.of_norm_le ?_).trans (((ht m (by omega) hm').add
    (ht k hk.1 hk.2)).add ((ht 1 le_rfl (by decide)).const_mul_left (m:ℝ)))
  intro X
  simp only [Real.norm_eq_abs]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro E _
  have he : (if m = 4 then selmerSize F 2 E else 1) = selmerSize F k E := by
    unfold k
    split <;> simp [h₁]
  rw [testedIncrement,abs_mul,selmerIncrement,he,h₁,mul_one]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hU X E)).trans
  have h₀ : 0 ≤ selmerSize F m E := by positivity
  have h₀' : 0 ≤ selmerSize F k E := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The high and exceptional parts are controlled even for signed tests.
The height cutoff may be chosen afresh for each test. -/
theorem IncrementComparison.full {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    {U : ℝ → IsoClass K → ℝ} (hU : ∀ X E, |U X E| ≤ 1)
    (hc : IncrementComparison F h m U)
    (hN : ∀ E, 0 < F.norm E) (h₁ : ∀ E, selmerSize F 1 E = 1)
    (hM : ∀ s : ℝ, 1 < s → Summable (heightMoment F correctedHeight s))
    (ha : ∀ s : ℝ, 1/2 < s → Summable (axisMoment F s))
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
      ∀ E, selmerSize F j E ≤ C*(F.norm E : ℝ)^ε) :
    ∃ δ : ℝ, 0 < δ ∧ (fun X => ∑ E ∈ sample F h X, testedIncrement F m m U X E)
      =O[atTop] fun X : ℝ => X^(5/6-δ) := by
  obtain ⟨γ,d,hγ,hγ',hd,he⟩ := ShellSaving.moving F h hc
  let ε := γ/48
  have hε : 0 < ε := by positivity
  obtain ⟨C,hC,hB⟩ := hb ε hε
  let δ := min d (γ/12)
  have hδ : δ ≤ γ/12 := min_le_right _ _
  have hδ' : δ ≤ d := min_le_left _ _
  have hhigh := testedIncrement_tail F h₁ hm hm' hU
    (fun X => highSample F h correctedHeight X (X^(1+γ)))
    (g := fun X : ℝ => X^(5/6-γ/6+2*ε))
    (fun j hj hj' => weighted_high_isBigO F h correctedHeight
      (fun E => zero_le_one.trans (correctedHeight_one_le E)) hN hε.le hC j
      (hB j hj hj') (hM _ (by linarith)))
  have haxis := testedIncrement_tail F h₁ hm hm' hU (axisSample F h)
    (g := fun X : ℝ => X^(1/2+2*ε))
    (fun j hj hj' => weighted_axes_isBigO F h hε.le hC j (hB j hj hj')
      (axisSample_isBigO_of_summable F h (by linarith) hN (ha _ (by linarith))))
  have hmain := he.trans (power_isBigO (show 5/6-d ≤ 5/6-δ by linarith))
  have hh := hhigh.trans (power_isBigO (show 5/6-γ/6+2*ε ≤ 5/6-δ by unfold ε; linarith))
  have hx := haxis.trans (power_isBigO (show 1/2+2*ε ≤ 5/6-δ by unfold ε; linarith))
  refine ⟨δ,lt_min hd (by positivity),((hmain.add hh).add hx).congr' ?_ EventuallyEq.rfl⟩
  exact Eventually.of_forall fun X =>
    (sum_split_height F h correctedHeight (testedIncrement F m m U X) X (X^(1+γ))).symm

def PowerZero (f : ℝ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ f =O[atTop] fun X : ℝ => X^(-δ)

theorem PowerZero.tendsto {f : ℝ → ℝ} (hf : PowerZero f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨_,hd,he⟩ := hf
  exact he.trans_tendsto (tendsto_rpow_neg_atTop hd)

theorem actualTestedIncrement (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    {U : ℝ → IsoClass K → ℝ} (hU : ∀ X E, |U X E| ≤ 1)
    (hc : IncrementComparison ((actualConductorData hC).family negative) h m U) :
    PowerZero (weightAverage ((actualConductorData hC).family negative) h
      (testedIncrement ((actualConductorData hC).family negative) m m U)) := by
  let W := actualConductorData hC
  let F := W.family negative
  have hb := (uniform_selmer_bounds_of_local_inertia W negative C hf hG
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).2
  obtain ⟨d,hd,he⟩ := IncrementComparison.full F h hm hm' hU hc W.candidateNorm_pos
    (selmerPointFamily_one _ _) (fun _ hs => actualHeightMoment hA hC negative hs)
    (fun _ hs => W.axisMoment_summable negative powerSelmerFiniteness_proved hs) hb
  obtain ⟨a,ha,hden⟩ := actualUnweightedDenominator hBW hA hC hS hP negative h
  have hnum : CountEstimate (fun X => ∑ E ∈ sample F h X, testedIncrement F m m U X E)
      (centralCountConstant hC) d 0 := by simpa [CountEstimate] using he
  refine ⟨min a d,lt_min ha hd,?_⟩
  have hh := ratio_error (centralCountConstant_positive hC hS) (lt_min ha hd)
    (hden.weaken (min_le_left _ _)) (hnum.weaken (min_le_right _ _))
  simp only [sub_zero] at hh
  exact hh

end SelmerRank
