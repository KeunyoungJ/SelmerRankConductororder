import SelmerRank.IncrementMean
import SelmerRank.CellRank

/-! Transfer the unweighted lower counts. For a fixed cell,
the *difference* of two empirical sums suffices. No second asymptotic
formula for the cell mass, nor any rate uniform in the cell, is required. -/

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Topology Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] {F : Family K} {h : FiniteCutoffs F}

theorem SampleCells.lowerCounts_of_difference {I : Type} (P : SampleCells K I)
    (h1 : P.LowerCounts F h (fun _ => 1) 1) {u : IsoClass K → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (he : ∀ i, Tendsto (weightAverage F h
      (fun X E => ind (P.inside i X E) * (u E - σ))) atTop (𝓝 0)) :
    P.LowerCounts F h u σ := by
  intro i
  obtain ⟨a,ha,hle⟩ := h1 i
  let e := weightAverage F h (fun X E => ind (P.inside i X E) * (u E - σ))
  have ht := (ha.const_mul σ).add (he i)
  rw [one_mul,add_zero] at ht
  refine ⟨fun X => σ*a X + e X,ht,?_⟩
  filter_upwards [hle] with X hX
  let T := sample F h X
  let v := fun E => ind (P.inside i X E)
  have hb := mul_le_mul_of_nonneg_left hX hσ
  apply (add_le_add_left hb (e X)).trans
  change σ * mean T (fun E => v E * 1) + mean T (fun E => v E * (u E-σ)) ≤
    mean T (fun E => v E * u E)
  rw [← mean_mul,← mean_add]
  exact mean_mono _ fun E _ => le_of_eq (by ring)

variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)

/-- The weighted increment on regular classes for each fixed twist cell.
The parameters of `ShellSaving` may depend on Γ and i. -/
def CellComparison (h : FiniteCutoffs (rootFamily R)) (m : ℕ) : Prop :=
  ∀ Γ (i : CellIndex H Γ), IncrementComparison (rootFamily R) h m
    (fun X E => ind (actualCellInside R H Γ i X E))

variable (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hcut : FiniteCutoffs (rootFamily R))

include hBW hA hP in
theorem actualCells_unweighted :
    Populated (rootFamily R) hcut ∧
    ∀ Γ, (actualTwistCells R H hR Γ).LowerCounts (rootFamily R) hcut (fun _ => 1) 1 := by
  let hS := localRootStability_conductor R hR
  obtain ⟨_,hd,hden⟩ := actualUnweightedDenominator hBW hA hC hS hP (rootNegative R) hcut
  have hc := centralCountConstant_positive hC hS
  refine ⟨populated_of_estimate _ _ hc hd hden,?_⟩
  intro Γ
  apply SampleCells.lowerCounts_of_subcounts _ _ _ hc (denominator_equiv hc hd hden)
  intro i
  simpa only [one_mul,mul_one] using actualCell_subcounts R H hR Γ i hBW hA hcut

include hBW hA hP hred hI hG hf in
theorem actualCells_of_shells {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (hs : IncrementComparison (rootFamily R) hcut m (fun _ _ => 1))
    {u : IsoClass K → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (he : ∀ E, u E - σ = selmerIncrement (rootFamily R) m E - (m:ℝ)) :
    Tendsto (avg (rootFamily R) hcut u) atTop (𝓝 σ) ∧
      (CellComparison R H hcut m →
        ∀ Γ, (actualTwistCells R H hR Γ).LowerCounts (rootFamily R) hcut u σ) := by
  let F := rootFamily R
  obtain ⟨hne,h1⟩ := actualCells_unweighted R H hBW hA hR hP hcut
  have ht := fun {U : ℝ → IsoClass K → ℝ} (hu : ∀ X E, |U X E| ≤ 1)
      (hc : IncrementComparison F hcut m U) =>
    (actualTestedIncrement hBW hA hC (localRootStability_conductor R hR) hP hred hI hG C hf
      (rootNegative R) hcut hm hm' hu hc).tendsto
  constructor
  · have hx := (ht (U:=fun _ _ => 1) (fun _ _ => by norm_num) hs).add_const σ
    rw [zero_add] at hx
    apply hx.congr'
    filter_upwards [hne] with X hX
    change mean (sample F hcut X) (fun E => 1 * (selmerIncrement F m E - (m:ℝ))) + σ =
      mean (sample F hcut X) u
    simp only [one_mul,← he,mean_sub,mean_const _ hX,sub_add_cancel,F]
  · intro hcells Γ
    apply SampleCells.lowerCounts_of_difference _ (h1 Γ) hσ
    intro i
    simp_rw [he]
    exact ht (U:=fun X E => ind (actualCellInside R H Γ i X E))
      (fun _ _ => by unfold ind; split <;> norm_num) (hcells Γ i)

end SelmerRank
