import SelmerRank.ActualMultiplicationMeanGoal
import SelmerRank.IncrementRank

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField Topology

namespace SelmerRank

section ActualCells
variable {K : Type} [Field K] [NumberField K] {F : Family K} {h : FiniteCutoffs F}
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
variable (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hcut : FiniteCutoffs (rootFamily R))
include hBW hA hP hred hI hf in
theorem actualCells_of_shells_actualMultiplication {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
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
    (actualTestedIncrement_actualMultiplication hBW hA hC (localRootStability_conductor R hR) hP hred hI C hf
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
end ActualCells

namespace TwistCells
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    {R : LocalRootNumberInput hC} {H : HilbertInput K}
    {h : FiniteCutoffs (rootFamily R)}
    {I : FiniteTwistGroup K → Type} (Q : ∀ G, TwistCells R H G (I G))
    (hne : Populated (rootFamily R) h)
    (h1 : ∀ G, (Q G).LowerCounts (rootFamily R) h (fun _ => 1) 1)
    (hp : ∃ G, 0 < (Q G).κ)
    (hMW : MordellWeilInput K) (hfin : ∀ E, Finite ((rootFamily R).selmer 5 E))
    (ht : Tendsto (selmerAverage (rootFamily R) h 5) atTop (𝓝 6))

include hne h1 hp hMW hfin ht in
/-- Rank bounds with absolute parity. Absolute algebraic rank parity is a separate obligation. -/
theorem rank_of_cells_actualMultiplication
    (h5 : ∀ G, (Q G).LowerCounts (rootFamily R) h (selmerSize (rootFamily R) 5) 6)
    (hpar : ∀ E, rootNegative R E = decide (classRank K E % 2 = 1)) :
    RankGoal (rootFamily R) := by
  apply rankGoal_of_five_limits _ _ (matching Q hne h1 hp) hne ht
    (selmerPointFamily_rank_bound _ _ hMW
      (fun E => actualDivisionPoint_small E 5 (by decide) (by decide)) hfin) _ hpar
  exact fun G => (Q G).weighted (fun _ => by positivity) (h5 G) ht

include hne h1 hp hMW hfin ht in
/-- Rank bounds without Sha finiteness. For the totally real branch take the 5-corank itself.
Only the factors at 2,4 and a lower bound at 5 are needed. -/
theorem rankWithoutSha_of_cells_actualMultiplication
    (hDavg : Tendsto (avg (rootFamily R) h
      (fun E => selmerSize (rootFamily R) 4 E - selmerSize (rootFamily R) 2 E)) atTop (𝓝 4))
    (hD : ∀ G, (Q G).LowerCounts (rootFamily R) h
      (fun E => selmerSize (rootFamily R) 4 E - selmerSize (rootFamily R) 2 E) 4)
    (h5 : NumberField.IsTotallyReal K → ∀ G,
      (Q G).LowerCounts (rootFamily R) h (selmerSize (rootFamily R) 5) 6)
    (m₂ m₅ : IsoClass K → ℕ)
    (hr₂ : ∀ E, classRank K E ≤ m₂ E)
    (hf₂ : ∀ E, ∃ A B : ℝ, 1 ≤ A ∧ A ≤ B ∧
      selmerSize (rootFamily R) 2 E = 2^(m₂ E)*A ∧ selmerSize (rootFamily R) 4 E = 4^(m₂ E)*B)
    (hp₂ : ∀ G : FiniteTwistGroup K, RelativeParity (rootFamily R) (twistPartition G.val) m₂)
    (hr₅ : NumberField.IsTotallyReal K → ∀ E, classRank K E ≤ m₅ E)
    (hs₅ : NumberField.IsTotallyReal K → ∀ E, (5:ℝ)^(m₅ E) ≤ selmerSize (rootFamily R) 5 E)
    (hp₅ : NumberField.IsTotallyReal K → ∀ E, rootNegative R E = decide (m₅ E % 2 = 1)) :
    RankWithoutShaGoal (rootFamily R) := by
  have hd (E : IsoClass K) : (4:ℝ)^(m₂ E) - 2^(m₂ E) ≤
      selmerSize (rootFamily R) 4 E - selmerSize (rootFamily R) 2 E := by
    obtain ⟨A,B,ha,hb,h₂,h₄⟩ := hf₂ E
    exact difference_of_kummer_sizes _ _ _ A B ha hb h₂ h₄
  have hnon (E : IsoClass K) : 0 ≤ selmerSize (rootFamily R) 4 E - selmerSize (rootFamily R) 2 E :=
    (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) _)).trans (hd E)
  refine rankWithoutShaGoal_of_mixed_limits _ _ (matching Q hne h1 hp) hne ht
    (selmerPointFamily_rank_bound _ _ hMW
      (fun E => actualDivisionPoint_small E 5 (by decide) (by decide)) hfin)
    (fun G => (Q G).weighted hnon (hD G) hDavg)
    (fun hreal G => (Q G).weighted (fun _ => by positivity) (h5 hreal G) ht)
    m₂ m₅ hr₂ hd hp₂ hr₅ hs₅ ?_
  intro hreal G E E' _ _
  change _ ↔ rootNegative R E = rootNegative R E'
  rw [hp₅ hreal E,hp₅ hreal E']
  have hm (e : IsoClass K) : m₅ e % 2 = 0 ∨ m₅ e % 2 = 1 := by omega
  rcases hm E with hx|hx <;> rcases hm E' with hy|hy <;> simp [parity,hx,hy]
end TwistCells

section RankFromShells
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (hMW : MordellWeilInput K)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hA hR hP hred hI hf hGood hKT hMW

/-- Rank bounds with Sha finiteness. Only level five is used in the counts.
For `hpar`, use `rankParity_of_sha_finiteness_actualMultiplication`. -/
theorem actualRankGoal_of_shells_actualMultiplication
    (hs : IncrementComparison F₀ h₀ 5 (fun _ _ => 1))
    (hc : CellComparison R H h₀ 5)
    (hpar : ∀ E, rootNegative R E = decide (classRank K E % 2 = 1)) : RankGoal F₀ := by
  obtain ⟨hne,h1⟩ := actualCells_unweighted R H hBW hA hR hP h₀
  obtain ⟨ht,h5⟩ := actualCells_of_shells_actualMultiplication R H hBW hA hR hP hred hI C hf h₀
    (m:=5) (by decide) (by decide) hs (u:=selmerSize F₀ 5) (σ:=6) (by norm_num)
    (fun E => by norm_num [selmerIncrement]; ring)
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) (rootNegative R)
    C hf (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
  exact TwistCells.rank_of_cells_actualMultiplication (fun Γ => actualTwistCells R H hR Γ) hne h1
    (actualTwistCells_positive R H hR hGood hKT) hMW (hfin 5 (by decide) le_rfl) ht
    (h5 hc) hpar

/-- Rank bounds without Sha finiteness. Only the totally real branch needs the level-five
cell test. No assumption about the finiteness of Sha or rank parity. -/
theorem actualRankWithoutShaGoal_of_shells_actualMultiplication
    (hs : IncrementComparison F₀ h₀ 5 (fun _ _ => 1))
    (hs₄ : IncrementComparison F₀ h₀ 4 (fun _ _ => 1))
    (hc₄ : CellComparison R H h₀ 4)
    (hc₅ : NumberField.IsTotallyReal K → CellComparison R H h₀ 5)
    (m₂ m₅ : IsoClass K → ℕ)
    (hr₂ : ∀ E, classRank K E ≤ m₂ E)
    (hf₂ : ∀ E, ∃ A B : ℝ, 1 ≤ A ∧ A ≤ B ∧
      selmerSize F₀ 2 E = 2^(m₂ E)*A ∧ selmerSize F₀ 4 E = 4^(m₂ E)*B)
    (hp₂ : ∀ Γ : FiniteTwistGroup K, RelativeParity F₀ (twistPartition Γ.val) m₂)
    (hr₅ : NumberField.IsTotallyReal K → ∀ E, classRank K E ≤ m₅ E)
    (hs₅ : NumberField.IsTotallyReal K → ∀ E, (5:ℝ)^(m₅ E) ≤ selmerSize F₀ 5 E)
    (hp₅ : NumberField.IsTotallyReal K → ∀ E, rootNegative R E = decide (m₅ E % 2 = 1)) :
    RankWithoutShaGoal F₀ := by
  obtain ⟨hne,h1⟩ := actualCells_unweighted R H hBW hA hR hP h₀
  obtain ⟨ht,h5⟩ := actualCells_of_shells_actualMultiplication R H hBW hA hR hP hred hI C hf h₀
    (m:=5) (by decide) (by decide) hs (u:=selmerSize F₀ 5) (σ:=6) (by norm_num)
    (fun E => by norm_num [selmerIncrement]; ring)
  obtain ⟨hd,h4⟩ := actualCells_of_shells_actualMultiplication R H hBW hA hR hP hred hI C hf h₀
    (m:=4) (by decide) (by decide) hs₄ (u:=fun E => selmerSize F₀ 4 E - selmerSize F₀ 2 E)
    (σ:=4) (by norm_num) (fun E => by norm_num [selmerIncrement])
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) (rootNegative R)
    C hf (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
  exact TwistCells.rankWithoutSha_of_cells_actualMultiplication (fun Γ => actualTwistCells R H hR Γ) hne h1
    (actualTwistCells_positive R H hR hGood hKT) hMW (hfin 5 (by decide) le_rfl) ht
    hd (h4 hc₄) (fun hreal => h5 (hc₅ hreal)) m₂ m₅ hr₂ hf₂ hp₂ hr₅ hs₅ hp₅
end RankFromShells

end SelmerRank
