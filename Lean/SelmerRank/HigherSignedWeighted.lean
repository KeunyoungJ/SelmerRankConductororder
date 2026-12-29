import SelmerRank.HigherIncrementFour
import SelmerRank.HigherIncrementFive

/-! For a fixed twist cell the centered weighted sum has a power
saving after division by the full conductor sample. The exponent may
depend on the cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized WeilPairAdmissible QuarticPoint HigherLocalComparison

variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hA : ClosedPointSupportBound K) (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hBW : BarroeroWidmerProjectionInput)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)

include hR hP hred hI hf hBW in
theorem cell_power_saving {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (hs : CellComparison R H h₀ m)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) :
    PowerZero (weightAverage F₀ h₀ (fun X E => ind (actualCellInside R H Γ i X E) *
      (selmerIncrement F₀ m E - (m:ℝ)))) :=
  actualTestedIncrement_actualMultiplication hBW.basic (fixedExtension_of_supportBound hA)
    hC (localRootStability_conductor R hR) hP hred hI C hf (rootNegative R)
    h₀ hm hm' (fun X E => by unfold ind; split <;> norm_num) (hs Γ i)

end SelmerRank.HigherRecord
