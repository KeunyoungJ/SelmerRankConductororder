import SelmerRank.CenteredShell
import SelmerRank.ContentShellRelativeRank

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open NumberField Filter SelmerRank.ContentShell
open scoped Classical NumberField Topology

namespace SelmerRank.Centered
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
variable (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hP : PotentiallyMultiplicativeInput hC) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)

variable {hC}
variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) (hGood : GoodRamifiedReductionInput K)
    (hKT : KramerTunnellGoodInput R)

local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)

include hBW hP hred hI hf hR hGood hKT in
theorem relativeRank (r₄ r₅ : ℝ)
    (ho₄ : UnitComparison hC 4 r₄) (ho₅ : UnitComparison hC 5 r₅)
    (ht₄ : Calibration (rootFamily R) h₀ 4 r₄)
    (ht₅ : Calibration (rootFamily R) h₀ 5 r₅)
    (hc₄ : CellComparison R H 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → CellComparison R H 5 r₅)
    (hKTall : KramerTunnellNonsquare R) (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) :=
  actualRankWithoutShaGoal_of_extension_parity_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT
    r₄ r₅ (unit hC (rootNegative R) h₀ hBW (fixedExtension_of_supportBound hA) (localRootStability_conductor R hR) hP ho₄)
    (unit hC (rootNegative R) h₀ hBW (fixedExtension_of_supportBound hA) (localRootStability_conductor R hR) hP ho₅)
    (calibrated hC hBW hA hP hred hI C hf (rootNegative R) (localRootStability_conductor R hR)
      (by decide) (by decide) ho₄ ht₄).2
    (calibrated hC hBW hA hP hred hI C hf (rootNegative R) (localRootStability_conductor R hR)
      (by decide) (by decide) ho₅ ht₅).2
    (fun Γ i => cell R H h₀ hBW (fixedExtension_of_supportBound hA) hR hc₄ Γ i)
    (fun hr Γ i => cell R H h₀ hBW (fixedExtension_of_supportBound hA) hR (hc₅ hr) Γ i) hKTall hK hGM

end SelmerRank.Centered
