import SelmerRank.OrbitTorsionRemoval
import SelmerRank.ClosedPointSupportBound

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative

def TorsionFreeUnitOrbitEstimate (h : FiniteCutoffs F₀) (m : ℕ) (r : ℝ) : Prop :=
  ShellApprox (torsionFreeOrbitShell F₀ h m (fun _ _ => 1))
    (fun X Z => r*pairShellVolume (rawPairVolume hC) K X Z)

theorem TorsionFreeUnitOrbitEstimate.to_unit
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (h : FiniteCutoffs F₀) {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (ho : TorsionFreeUnitOrbitEstimate hC negative h m r) :
    UnitOrbitEstimate hC negative h m r := by
  simpa only [one_mul,UnitOrbitEstimate] using
    shellApprox_restore_torsion hC hred hI hG C hf negative h hm hm'
      (fun _ _ => 1) (fun _ _ => by norm_num) _ ho

variable (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)

local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative

include hBW hS hP hred hI hG hf in
theorem actualMeanGoal_of_torsionFree_orbits
    (r : ℕ → ℝ)
    (ho : ∀ m, 2 ≤ m → m ≤ 5 → TorsionFreeUnitOrbitEstimate hC negative h₀ m (r m))
    (ht : ∀ m, 2 ≤ m → m ≤ 5 → HeightIncrementLimit F₀ h₀ m) : MeanGoal F₀ :=
  actualMeanGoal_of_unit_orbits hC negative hBW (fixedExtension_of_supportBound hA)
    hS hP hred hI hG C hf r
    (fun m hm hm' => (ho m hm hm').to_unit hC negative hred hI hG C hf h₀ hm hm') ht

section Cell
variable {hC} (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (i : CellIndex H Γ)

def TorsionFreeCellOrbitEstimate (h : FiniteCutoffs (rootFamily R)) (m : ℕ) (r : ℝ) : Prop :=
  ShellApprox (torsionFreeOrbitShell (rootFamily R) h m (fun X E => ind (actualCellInside R H Γ i X E)))
    (fun X Z => r*pairShellVolume (cellPairVolume R H Γ i) K X Z)

include hred hI hG hf in
theorem TorsionFreeCellOrbitEstimate.to_cell
    (h : FiniteCutoffs (rootFamily R)) {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (ho : TorsionFreeCellOrbitEstimate R H Γ i h m r) :
    CellOrbitEstimate R H Γ i h m r :=
  shellApprox_restore_torsion hC hred hI hG C hf (rootNegative R) h hm hm'
    (fun X E => ind (actualCellInside R H Γ i X E)) (fun X E => by unfold ind; split <;> norm_num) _ ho

end Cell
end SelmerRank
