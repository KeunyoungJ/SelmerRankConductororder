import SelmerRank.CellPairVolume
import SelmerRank.UnitOrbitTransfer

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

def CellOrbitEstimate (h : FiniteCutoffs (rootFamily R)) (m : ℕ) (r : ℝ) : Prop :=
  ShellApprox (shellSum (rootFamily R) h (fun X E =>
    ind (actualCellInside R H Γ i X E)*classExactOrderCount m E))
    (fun X Z => r*pairShellVolume (cellPairVolume R H Γ i) K X Z)

theorem CellOrbitEstimate.to_common (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (h : FiniteCutoffs (rootFamily R)) {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (ho : CellOrbitEstimate R H Γ i h m r) :
    CommonShellCount (rootFamily R) h m r (fun X E => ind (actualCellInside R H Γ i X E)) := by
  apply ExactOrbitShellCount.to_increment hC hred hI hG C hf (rootNegative R) h hm hm' _
    (fun X E => by unfold ind; split <;> norm_num)
  exact (cellPairShell_approx R H hR Γ i hBW hA h).exactOrbit ho

end SelmerRank
