import SelmerRank.PairShellVolume
import SelmerRank.SelmerDescent
import SelmerRank.RankShellTransfer

/-! The remaining unit-test estimate uses only the exact-order numerator.
The denominator volume and the finite generation of rational points
are proved on the common path. -/

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative

def UnitOrbitEstimate (h : FiniteCutoffs F₀) (m : ℕ) (r : ℝ) : Prop :=
  ShellApprox (shellSum F₀ h (fun _ E => classExactOrderCount m E))
    (fun X Z => r*pairShellVolume (rawPairVolume hC) K X Z)

variable (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
local notation "h₀" => actualFiniteCutoffs hA hC negative

include hBW hS hP hred hI hG hf in
theorem UnitOrbitEstimate.to_common {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (ho : UnitOrbitEstimate hC negative h₀ m r) :
    CommonShellCount F₀ h₀ m r (fun _ _ => 1) := by
  apply ExactOrbitShellCount.to_increment hC hred hI hG C hf negative h₀ hm hm' _
    (fun _ _ => by norm_num)
  apply (unitPairShell_approx hC negative hBW hA hS hP h₀).exactOrbit
  simpa only [one_mul, UnitOrbitEstimate] using ho

include hBW hS hP hred hI hG hf in
theorem actualMeanGoal_of_unit_orbits
    (r : ℕ → ℝ)
    (ho : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → UnitOrbitEstimate hC negative h₀ m (r m))
    (ht : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → HeightIncrementLimit F₀ h₀ m) : MeanGoal F₀ := by
  apply actualMeanGoal_of_common_shells hBW hA hC hS hP hred hI hG C hf negative r _ ht
  exact fun m hm hm' => (ho m hm hm').to_common hC negative hBW hA hS hP hred hI hG C hf hm hm'

end SelmerRank
