import SelmerRank.IncrementCells

/-! The H and S rank targets do not require the full four-level mean.
In particular the level-four comparison uses the increment S₄−S₂ itself. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (hMW : MordellWeilInput K)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hA hR hP hred hI hG hf hGood hKT hMW

/-- Rank bounds with Sha finiteness. Only level five is used in the counts.
The absolute parity statement is still an arithmetic obligation. -/
theorem actualRankGoal_of_shells
    (hs : IncrementComparison F₀ h₀ 5 (fun _ _ => 1))
    (hc : CellComparison R H h₀ 5)
    (hpar : ∀ E, rootNegative R E = decide (classRank K E % 2 = 1)) : RankGoal F₀ := by
  obtain ⟨hne,h1⟩ := actualCells_unweighted R H hBW hA hR hP h₀
  obtain ⟨ht,h5⟩ := actualCells_of_shells R H hBW hA hR hP hred hI hG C hf h₀
    (m:=5) (by decide) (by decide) hs (u:=selmerSize F₀ 5) (σ:=6) (by norm_num)
    (fun E => by norm_num [selmerIncrement]; ring)
  have hfin := (uniform_selmer_bounds_of_local_inertia (actualConductorData hC) (rootNegative R)
    C hf hG (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
  exact TwistCells.rank_of_cells (fun Γ => actualTwistCells R H hR Γ) hne h1
    (actualTwistCells_positive R H hR hGood hKT) hMW hG (hfin 5 (by decide) le_rfl) ht
    (h5 hc) hpar

/-- Rank bounds without Sha finiteness. Only the totally real branch needs the level-five
cell test. No assumption about the finiteness of Sha or rank parity. -/
theorem actualRankWithoutShaGoal_of_shells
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
  obtain ⟨ht,h5⟩ := actualCells_of_shells R H hBW hA hR hP hred hI hG C hf h₀
    (m:=5) (by decide) (by decide) hs (u:=selmerSize F₀ 5) (σ:=6) (by norm_num)
    (fun E => by norm_num [selmerIncrement]; ring)
  obtain ⟨hd,h4⟩ := actualCells_of_shells R H hBW hA hR hP hred hI hG C hf h₀
    (m:=4) (by decide) (by decide) hs₄ (u:=fun E => selmerSize F₀ 4 E - selmerSize F₀ 2 E)
    (σ:=4) (by norm_num) (fun E => by norm_num [selmerIncrement])
  have hfin := (uniform_selmer_bounds_of_local_inertia (actualConductorData hC) (rootNegative R)
    C hf hG (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
  exact TwistCells.rankWithoutSha_of_cells (fun Γ => actualTwistCells R H hR Γ) hne h1
    (actualTwistCells_positive R H hR hGood hKT) hMW hG (hfin 5 (by decide) le_rfl) ht
    hd (h4 hc₄) (fun hreal => h5 (hc₅ hreal)) m₂ m₅ hr₂ hf₂ hp₂ hr₅ hs₅ hp₅

end SelmerRank
