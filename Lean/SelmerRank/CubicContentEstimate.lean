import SelmerRank.CubicShellApprox
import SelmerRank.CubicCellRecord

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
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hM : MattuckInput K) (hO : CubicOrrSiegelCoverInput K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hSplit : ∀ p : Pair K, ¬rationalTorsionException 3 (pairClass p) → CubicSelmerSplit p)

include hBW hA hst hP h hInv hs hf hM hO hred hI hSplit in
theorem cubicUnitEstimate : UnitEstimate hC 3 (cubicWeilCovolume K).toReal := by
  intro c
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  let a := chosenContent c
  let S := quarticWeightExceptionalPlaces a
  let k := cubicConductorPrecision hC hst hP
  have hk : 6 ≤ k := cubicConductorPrecision_ge hC hst hP
  apply cubicContentShell_of_nonsection v₀ (hInv v₀) hC hred hI C hf negative h hSplit
    (fun _ _ => 1) (fun _ _ => by norm_num) c (fun X Z =>
      (cubicWeilCovolume K).toReal * (rawPairVolume hC X (2*Z) - rawPairVolume hC X Z))
  exact cubicNonsectionGraph_approx hBW hA hC hst hP negative h hInv hs C hf a S le_rfl hO k hk
    quarticConductorCutGraph quarticConductorCutGraph_definable (fun _ => 1)
    (cubicConductorParameter a hC k) (fun _ _ => 1) (rawPairVolume hC)
    (fun _ => by norm_num) (fun _ _ => by norm_num)
    (fun X Z _ _ q => cubicShellTestMatches_conductor a hC hst hP k le_rfl X Z S le_rfl hInv hs q)
    (fun X Z d _ hz _ => shell_unweighted hInv hs a hC hst hP k le_rfl S le_rfl hM X Z d hz)

include hBW hA hst hP h hInv hs hf hM hO hred hI hSplit in
theorem cubicCellEstimate (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) : CellEstimate R H 3 (cubicWeilCovolume K).toReal := by
  intro Γ i c
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  let a := chosenContent c
  let S := quarticWeightExceptionalPlaces a ∪ i.1.1
  have hS : quarticWeightExceptionalPlaces a ⊆ S := Finset.subset_union_left
  have hi : i.1.1 ⊆ S := Finset.subset_union_right
  let k := cubicCellPrecision R H Γ i hR
  have hk : 6 ≤ k := cubicCellPrecision_ge R H Γ i hR
  let U := fun X E => ind (actualCellInside R H Γ i X E)
  have hu (X E) : |U X E| ≤ 1 := (abs_of_nonneg (ind_bounds _).1).trans_le (ind_bounds _).2
  apply cubicContentShell_of_nonsection v₀ (hInv v₀) hC hred hI C hf negative h hSplit U hu c
    (fun X Z => (cubicWeilCovolume K).toReal *
      (cellPairVolume R H Γ i X (2*Z) - cellPairVolume R H Γ i X Z))
  exact cubicNonsectionGraph_approx hBW hA hC hst hP negative h hInv hs C hf a S hS hO k hk
    (quarticCellCutGraph H Γ i) (quarticCellCutGraph_definable H Γ i)
    (cubicCellWeight R H Γ i a k) (fun X _ => quarticCellParameter H Γ i a X)
    (fun X p => U X (pairClass p)) (cellPairVolume R H Γ i)
    (cubicCellWeight_abs R H Γ i a k) (fun X p => hu X (pairClass p))
    (fun X Z hx _ q => cubicShellTestMatches_cell R H Γ i hR a k le_rfl S hi X Z hx hInv hs q)
    (fun X Z d hx hz _ => cubicShellMain_cell R H Γ i hR a k le_rfl S hi hInv hs hM X Z d hx hz)

end SelmerRank.CubicPoint
