import SelmerRank.CubicLevelThree
import SelmerRank.CubicWeilThree
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open CubicSiegel CubicArchVolume CubicFiniteProduct QuarticComparison ContentShell
variable {K : Type} [Field K] [NumberField K]

open QuarticPoint (WeilPGL2Input quarticCellCutGraph quarticCellCutGraph_definable quarticCellParameter)

variable (hW : WeilPGL2Input K) (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hM : MattuckInput K) (hO : CubicOrrSiegelCoverInput K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hSplit : ∀ p : Pair K, ¬rationalTorsionException 3 (pairClass p) → CubicSelmerSplit p)


local notation "F₀" => WildExponents.family (actualConductorData hC) negative
local notation "h₀" => actualFiniteCutoffs hA hC negative

theorem cubicWeilCovolume_toReal (hW : WeilPGL2Input K) :
    (cubicWeilCovolume K).toReal = 3 := by
  rw [CubicWeilUnfold.cubicWeilCovolume_three hW]
  norm_num

include hW hBW hA hst hP hInv hs hf hM hO hred hI hSplit in
theorem levelThreeConductorMean_of_weil  :
    Populated F₀ h₀ ∧ (∀ E, Finite ((F₀).selmer 3 E)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ErrorAt F₀ h₀ δ 3 4  :=
  levelThreeConductorMean hBW hA hC hst hP negative hInv hs C hf hM hO hred hI hSplit
    (cubicWeilCovolume_toReal hW)

include hW hBW hA hst hP hInv hs hf hM hO hred hI hSplit in
theorem levelThreeCellComparison_of_weil
   (R : LocalRootNumberInput hC) (H : HilbertInput K) (hR : LocalRootStability R)
    (hcut : FiniteCutoffs (rootFamily R)) :
    CellComparison R H hcut 3  :=
  levelThreeCellComparison hBW hA hC hst hP hInv hs C hf hM hO hred hI hSplit
    (cubicWeilCovolume_toReal hW) R H hR hcut

end SelmerRank.CubicPoint
