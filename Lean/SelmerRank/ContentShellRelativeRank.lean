import SelmerRank.ContentShellTransfer
import SelmerRank.ActualMultiplicationCorankRank

/-! A dyadic estimate is enough. Aggregate over ideal classes
before applying the class multiplicity. In particular these inputs do not
require cumulative estimates at either endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank.ContentShell
variable {K : Type} [Field K] [NumberField K]

variable {hC : LocalConductorInput K}
variable (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hP : PotentiallyMultiplicativeInput hC) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)

variable  (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) (hGood : GoodRamifiedReductionInput K)
    (hKT : KramerTunnellGoodInput R)

local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)

include hBW hP hred hI hf hR hGood hKT in
theorem relativeRank (r₄ r₅ : ℝ)
    (ho₄ : UnitEstimate hC 4 r₄) (ho₅ : UnitEstimate hC 5 r₅)
    (ht₄ : Calibration (rootFamily R) h₀ 4 r₄)
    (ht₅ : Calibration (rootFamily R) h₀ 5 r₅)
    (hc₄ : CellEstimate R H 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → CellEstimate R H 5 r₅)
    (hKTall : KramerTunnellNonsquare R) (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) :=
  actualRankWithoutShaGoal_of_extension_parity_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT
    r₄ r₅ (contentEstimate_transfer hC (rootNegative R) h₀ ho₄)
    (contentEstimate_transfer hC (rootNegative R) h₀ ho₅)
    (calibrated hC hBW hA hP hred hI C hf (rootNegative R) (localRootStability_conductor R hR)
      (by decide) (by decide) ho₄ ht₄).2
    (calibrated hC hBW hA hP hred hI C hf (rootNegative R) (localRootStability_conductor R hR)
      (by decide) (by decide) ho₅ ht₅).2
    (fun Γ i => contentEstimate_transfer hC (rootNegative R) h₀ (hc₄ Γ i))
    (fun hr Γ i => contentEstimate_transfer hC (rootNegative R) h₀ (hc₅ hr Γ i)) hKTall hK hGM

end SelmerRank.ContentShell
