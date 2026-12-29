import SelmerRank.ActualMultiplicationShellAnalysis

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField Topology

namespace SelmerRank

section Calibration
variable {K : Type} [Field K] [NumberField K]
variable (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)

local notation "F₀" => WildExponents.family (actualConductorData hC) negative
local notation "h₀" => actualFiniteCutoffs hA hC negative

include hBW hA hS hP hR hI hf in
theorem CommonShellCount.calibrate_actualMultiplication {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    {r : ℝ} (hs : CommonShellCount F₀ h₀ m r (fun _ _ => 1))
    (ht : HeightIncrementLimit F₀ h₀ m) :
    r = m :=
  actualHeight_calibration_of_shell_actualMultiplication hBW hA hC hS hP hR hI C hf negative h₀ hm hm' r
    (hs.saving hC negative h₀ (fun _ _ => by norm_num)) ht

include hBW hA hS hP hR hI hf in
theorem actualMeanGoal_of_common_shells_actualMultiplication
    (hr : ℕ → ℝ)
    (hs : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → CommonShellCount F₀ h₀ m (hr m) (fun _ _ => 1))
    (ht : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → HeightIncrementLimit F₀ h₀ m) : MeanGoal F₀ := by
  apply actualMeanGoal_of_shells_actualMultiplication hBW hA hC hS hP hR hI C hf negative
  intro m hm hm'
  have hh := hs m hm hm'
  have he := hh.calibrate_actualMultiplication hBW hA hC hS hP hR hI C hf negative hm hm' (ht m hm hm')
  rw [he] at hh
  exact hh.saving hC negative h₀ (fun _ _ => by norm_num)
end Calibration

section Unit
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative
variable (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
local notation "h₀" => actualFiniteCutoffs hA hC negative

include hBW hS hP hred hI hf in
theorem UnitOrbitEstimate.to_common_actualMultiplication {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (ho : UnitOrbitEstimate hC negative h₀ m r) :
    CommonShellCount F₀ h₀ m r (fun _ _ => 1) := by
  apply ExactOrbitShellCount.to_increment_actualMultiplication hC hred hI C hf negative h₀ hm hm' _
    (fun _ _ => by norm_num)
  apply (unitPairShell_approx hC negative hBW hA hS hP h₀).exactOrbit
  simpa only [one_mul, UnitOrbitEstimate] using ho

include hBW hS hP hred hI hf in
theorem actualMeanGoal_of_unit_orbits_actualMultiplication
    (r : ℕ → ℝ)
    (ho : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → UnitOrbitEstimate hC negative h₀ m (r m))
    (ht : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → HeightIncrementLimit F₀ h₀ m) : MeanGoal F₀ := by
  apply actualMeanGoal_of_common_shells_actualMultiplication hBW hA hC hS hP hred hI C hf negative r _ ht
  exact fun m hm hm' => (ho m hm hm').to_common_actualMultiplication hC negative hBW hA hS hP hred hI C hf hm hm'
end Unit

section CellOrbit
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
theorem CellOrbitEstimate.to_common_actualMultiplication (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (h : FiniteCutoffs (rootFamily R)) {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (ho : CellOrbitEstimate R H Γ i h m r) :
    CommonShellCount (rootFamily R) h m r (fun X E => ind (actualCellInside R H Γ i X E)) := by
  apply ExactOrbitShellCount.to_increment_actualMultiplication hC hred hI C hf (rootNegative R) h hm hm' _
    (fun X E => by unfold ind; split <;> norm_num)
  exact (cellPairShell_approx R H hR Γ i hBW hA h).exactOrbit ho
end CellOrbit

section TorsionFree
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative
theorem TorsionFreeUnitOrbitEstimate.to_unit_actualMultiplication
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (h : FiniteCutoffs F₀) {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (ho : TorsionFreeUnitOrbitEstimate hC negative h m r) :
    UnitOrbitEstimate hC negative h m r := by
  simpa only [one_mul,UnitOrbitEstimate] using
    shellApprox_restore_torsion_actualMultiplication hC hred hI C hf negative h hm hm'
      (fun _ _ => 1) (fun _ _ => by norm_num) _ ho

variable (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)

local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative

include hBW hS hP hred hI hf in
theorem actualMeanGoal_of_torsionFree_orbits_actualMultiplication
    (r : ℕ → ℝ)
    (ho : ∀ m, 2 ≤ m → m ≤ 5 → TorsionFreeUnitOrbitEstimate hC negative h₀ m (r m))
    (ht : ∀ m, 2 ≤ m → m ≤ 5 → HeightIncrementLimit F₀ h₀ m) : MeanGoal F₀ :=
  actualMeanGoal_of_unit_orbits_actualMultiplication hC negative hBW (fixedExtension_of_supportBound hA)
    hS hP hred hI C hf r
    (fun m hm hm' => (ho m hm hm').to_unit_actualMultiplication hC negative hred hI C hf h₀ hm hm') ht
section Cell
variable {hC} (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (i : CellIndex H Γ)
include hred hI hf in
theorem TorsionFreeCellOrbitEstimate.to_cell_actualMultiplication
    (h : FiniteCutoffs (rootFamily R)) {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (ho : TorsionFreeCellOrbitEstimate R H Γ i h m r) :
    CellOrbitEstimate R H Γ i h m r :=
  shellApprox_restore_torsion_actualMultiplication hC hred hI C hf (rootNegative R) h hm hm'
    (fun X E => ind (actualCellInside R H Γ i X E)) (fun X E => by unfold ind; split <;> norm_num) _ ho
end Cell
end TorsionFree

end SelmerRank
