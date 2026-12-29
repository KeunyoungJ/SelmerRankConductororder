import SelmerRank.CenteredShell
import SelmerRank.ContentShellAbsoluteRank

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
theorem absoluteRank (r : ℝ) (ho : UnitComparison hC 5 r)
    (ht : Calibration (rootFamily R) h₀ 5 r) (hc : CellComparison R H 5 r)
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) :=
  actualRankGoal_of_torsionFree_orbits_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT r
    (unit hC (rootNegative R) h₀ hBW (fixedExtension_of_supportBound hA) (localRootStability_conductor R hR) hP ho)
    (calibrated hC hBW hA hP hred hI C hf (rootNegative R) (localRootStability_conductor R hR)
      (by decide) (by decide) ho ht).2
    (fun Γ i => cell R H h₀ hBW (fixedExtension_of_supportBound hA) hR hc Γ i) hSha hpar

end SelmerRank.Centered
