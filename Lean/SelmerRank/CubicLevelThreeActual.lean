import SelmerRank.CubicSplitNorm

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open CubicSiegel CubicArchVolume CubicFiniteProduct QuarticComparison ContentShell
variable {K : Type} [Field K] [NumberField K]

open QuarticPoint (WeilPGL2Input)

variable (hW : WeilPGL2Input K) (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hM : MattuckInput K) (hO : CubicOrrSiegelCoverInput K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)

local notation "F₀" => WildExponents.family (actualConductorData hC) negative
local notation "h₀" => actualFiniteCutoffs hA hC negative

include hW hBW hA hst hP hInv hs hf hM hO hred hI in
theorem levelThreeConductorMean_actual :
    Populated F₀ h₀ ∧ (∀ E, Finite ((F₀).selmer 3 E)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ErrorAt F₀ h₀ δ 3 4 :=
  levelThreeConductorMean_of_weil hW hBW hA hC hst hP negative hInv hs C hf hM hO hred hI
    (fun q _ => CubicSplitNorm.selmer_split hBW.basic q)

include hW hBW hA hst hP hInv hs hf hM hO hred hI in
theorem levelThreeCellComparison_actual
   (R : LocalRootNumberInput hC) (H : HilbertInput K) (hR : LocalRootStability R)
    (hcut : FiniteCutoffs (rootFamily R)) :
    CellComparison R H hcut 3 :=
  levelThreeCellComparison_of_weil hW hBW hA hC hst hP hInv hs C hf hM hO hred hI
    (fun q _ => CubicSplitNorm.selmer_split hBW.basic q) R H hR hcut

end SelmerRank.CubicPoint
