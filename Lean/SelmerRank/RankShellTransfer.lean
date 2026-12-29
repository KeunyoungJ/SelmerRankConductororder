import SelmerRank.ShellCalibrationTransfer
import SelmerRank.TwistNormParity

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}

def TotallyRealCorankParityInput (R : LocalRootNumberInput hC) (m : IsoClass K → ℕ) : Prop :=
  NumberField.IsTotallyReal K → ∀ E, (-1:ℝ)^(m E) = rootSign (rootNegative R E)

variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (hMW : MordellWeilInput K)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hG hf hGood hKT hMW in
/-- S uses the common shell estimates at levels four and five,
the qualitative height calibration, actual finite-level Kummer
factors, Kramer relative parity and the totally-real 5-parity theorem.
The comparisons with the actual infinite Selmer corank remain explicit. -/
theorem actualRankWithoutShaGoal_of_common_shells
    (r₄ r₅ : ℝ)
    (hs₄ : CommonShellCount F₀ h₀ 4 r₄ (fun _ _ => 1))
    (hs₅ : CommonShellCount F₀ h₀ 5 r₅ (fun _ _ => 1))
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 4 r₄
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 5 r₅
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (m₂ m₅ : IsoClass K → ℕ)
    (h₂ : @PrimaryCorankInput K _ _ 2 ⟨by decide⟩ m₂)
    (h₅ : NumberField.IsTotallyReal K → @PrimaryCorankInput K _ _ 5 ⟨by decide⟩ m₅)
    (hKTall : KramerTunnellParityInput R)
    (hK : KramerCorankComparison m₂)
    (hGM : TotallyRealCorankParityInput R m₅) :
    RankWithoutShaGoal F₀ := by
  let hS := localRootStability_conductor R hR
  have e₄ := hs₄.calibrate hBW hA hC hS hP hred hI hG C hf (rootNegative R) (by decide) (by decide) ht₄
  have e₅ := hs₅.calibrate hBW hA hC hS hP hred hI hG C hf (rootNegative R) (by decide) (by decide) ht₅
  have hcell₄ := cellComparison_of_common_shells hC R H h₀ e₄ hc₄
  have hcell₅ := fun hreal => cellComparison_of_common_shells hC R H h₀ e₅ (hc₅ hreal)
  rw [e₄] at hs₄
  rw [e₅] at hs₅
  exact actualRankWithoutShaGoal_of_primary R H hBW hA hR hP hred hI hG C hf hGood hKT hMW
    (hs₅.saving hC (rootNegative R) h₀ (fun _ _ => by norm_num))
    (hs₄.saving hC (rootNegative R) h₀ (fun _ _ => by norm_num))
    hcell₄ hcell₅ m₂ m₅ h₂ h₅
    (relativeParity_of_norm_formula R H hKTall m₂ hK)
    (fun hreal E => absParity_of_rootSign _ _ (hGM hreal E))

end SelmerRank
