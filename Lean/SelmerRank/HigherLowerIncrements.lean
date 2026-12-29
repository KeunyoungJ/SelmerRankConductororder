import SelmerRank.HigherSignedIncrement
import SelmerRank.QuarticLevelTwoConductor
import SelmerRank.CubicLevelThreeActual

/-! Fix the first two prime-level coefficients in the unit shell
comparison with the same actual conductor and finite cutoffs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open QuarticPoint QuarticComparison CubicPoint

variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hM : MattuckInput K) (negative : IsoClass K → Bool)

local notation "F₀" => WildExponents.family (actualConductorData hC) negative
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative

include hW hA hSt hP hred hI hf hBW hM in
theorem unit_increment_two (hO : QuarticOrrSiegelCoverInput K) (hHM : HasseMinkowskiTernaryInput K)
    (hCohen : CohenQuarticSpecializationInput) (hIgusa : IgusaLocalChangeOfVariablesInput K) :
    IncrementComparison F₀ h₀ 2 (fun _ _ => 1) := by
  apply signed_increment hC hred hI C hf negative _ 2 _ (by decide) (by decide)
    (fun _ _ => by norm_num)
  norm_num
  exact unitComparison_two hO hBW (fixedExtension_of_supportBound hA) hC hSt hP negative
    h₀ C hf hHM hred hI hCohen hIgusa hM hW

include hW hA hSt hP hred hI hf hBW hM in
theorem unit_increment_three (hO : CubicOrrSiegelCoverInput K)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v)) :
    IncrementComparison F₀ h₀ 3 (fun _ _ => 1) := by
  have h := cubicCommonShell hBW (fixedExtension_of_supportBound hA) hC hSt hP negative
    hInv hs C hf hM hO hred hI (fun q _ => CubicSplitNorm.selmer_split hBW.basic q)
  rw [cubicWeilCovolume_toReal hW] at h
  exact_mod_cast h.saving hC negative h₀ (fun _ _ => by norm_num)

end SelmerRank.HigherRecord
