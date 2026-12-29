import SelmerRank.CubicContentEstimate
import SelmerRank.ActualMultiplicationRankCells
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open CubicSiegel CubicArchVolume CubicFiniteProduct QuarticComparison ContentShell
variable {K : Type} [Field K] [NumberField K]

open QuarticPoint (quarticCellCutGraph quarticCellCutGraph_definable quarticCellParameter)

variable (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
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

include hBW hA hst hP hInv hs hf hM hO hred hI hSplit in
theorem cubicCommonShell :
    CommonShellCount F₀ h₀ 3 (cubicWeilCovolume K).toReal (fun _ _ => 1) := by
  have hu := contentEstimate_transfer hC negative h₀
    (cubicUnitEstimate hBW hA hC hst hP negative h₀ hInv hs C hf hM hO hred hI hSplit)
  have ho := TorsionFreeUnitOrbitEstimate.to_unit_actualMultiplication hC negative hred hI C hf h₀
    (by decide) (by decide) hu
  exact ho.to_common_actualMultiplication hC negative hBW.basic hA hst hP hred hI C hf
    (by decide) (by decide)

include hBW hA hst hP hInv hs hf hM hO hred hI hSplit in
theorem cubicHeightCalibration :
    (cubicWeilCovolume K).toReal = 3 ↔ HeightIncrementLimit F₀ h₀ 3 := by
  have hc := cubicCommonShell hBW hA hC hst hP negative hInv hs C hf hM hO hred hI hSplit
  constructor
  · intro he
    rw [he] at hc
    exact actualHeight_limit hBW.basic hA hC hst hP negative h₀ 3 3
      (hc.saving hC negative h₀ (fun _ _ => by norm_num))
      (height_axis_error_actualMultiplication hC hred hI C hf negative h₀ (m:=3) (by decide) (by decide) 3)
  · intro ht
    simpa using hc.calibrate_actualMultiplication hBW.basic hA hC hst hP hred hI C hf negative
      (by decide) (by decide) ht

include hBW hA hst hP hInv hs hf hM hO hred hI hSplit in
theorem levelThreeConductorMean (hr : (cubicWeilCovolume K).toReal = 3) :
    Populated F₀ h₀ ∧ (∀ E, Finite ((F₀).selmer 3 E)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ErrorAt F₀ h₀ δ 3 4 := by
  let F := F₀
  let h := h₀
  let hV : OpenAITheoremAForFixedExtension K := hA
  have hS := hst
  obtain ⟨_, hd, hden⟩ := actualDenominator_of_fixedExtension hBW.basic hV hC hS hP negative
  have hpop : Populated F h :=
    populated_of_estimate F h (centralCountConstant_positive hC hS) hd hden
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
    (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
  have hs' := cubicCommonShell hBW hA hC hst hP negative hInv hs C hf hM hO hred hI hSplit
  rw [hr] at hs'
  have hi := hs'.saving hC negative h (fun _ _ => by norm_num)
  have he := actualTestedIncrement_actualMultiplication hBW.basic hV hC hS hP hred hI C hf
    negative h (m := 3) (by decide) (by decide) (U := fun _ _ => 1)
    (fun _ _ => by norm_num) (by exact_mod_cast hi)
  have hm : PowerZero (fun X => selmerAverage F h 3 X - 4) := by
    convert testedIncrement_prime F h (m := 3) (by decide) hpop he using 1
    norm_num
  exact ⟨hpop, hfin 3 (by decide) (by decide), hm⟩

include hBW hA hst hP hInv hs hf hM hO hred hI hSplit in
theorem levelThreeCellComparison (hr : (cubicWeilCovolume K).toReal = 3)
    (R : LocalRootNumberInput hC) (H : HilbertInput K) (hR : LocalRootStability R)
    (hcut : FiniteCutoffs (rootFamily R)) :
    CellComparison R H hcut 3 := by
  have he := cubicCellEstimate hBW hA hC hst hP (rootNegative R) hcut hInv hs C hf hM hO hred hI hSplit R H hR
  apply cellComparison_of_common_shells hC R H hcut (r:=(cubicWeilCovolume K).toReal) (by simpa using hr)
  intro Γ i
  have ho : TorsionFreeCellOrbitEstimate R H Γ i hcut 3 (cubicWeilCovolume K).toReal :=
    contentEstimate_transfer hC (rootNegative R) hcut (he Γ i)
  exact (ho.to_cell_actualMultiplication hred hI C hf R H Γ i hcut (by decide) (by decide)
    ).to_common_actualMultiplication R H Γ i hBW.basic hA hR hred hI C hf hcut (by decide) (by decide)

end SelmerRank.CubicPoint
