import SelmerRank.QuarticCellAggregation
import SelmerRank.QuarticWeilInput

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticComparison
open QuarticPoint QuarticDescent
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R) (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hP : PotentiallyMultiplicativeInput hC) (hCut : FiniteCutoffs (rootFamily R))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hHM : HasseMinkowskiTernaryInput K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hCohen : CohenQuarticSpecializationInput) (hIgusa : IgusaLocalChangeOfVariablesInput K)
    (hM : MattuckInput K)

include hR hO hBW hA hP hCut C hf hHM hred hI hCohen hIgusa hM

theorem arithmeticOrbitShell_cellVolume_saving (hi : twistSpecialPrimes H Γ ⊆ i.1.1)
    (cl : ClassGroup (𝓞 K)) :
    UniformShellSaving (fun X Z =>
      arithmeticOrbitShell hC (fun X E => ind (actualCellInside R H Γ i X E)) cl X Z -
        quarticBodyCanonicalRatio K * cellShellVolume R H Γ i X Z) := by
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
  let : Fintype (QuarticAdelicClass K) := Fintype.ofFinite _
  let μ := quarticArchHaarMeasure K
  let w := (μ.real (quarticArchSmallWindow K))⁻¹
  obtain ⟨F,hF,hs⟩ := quarticCellIntegral_saving R H Γ i hR hi hO hBW hA hP hCut
    C hf hHM hred hI hCohen hIgusa hM cl
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,h⟩ := (UniformShellSaving.sum Finset.univ _ hs).mul w
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,?_⟩
  intro X Z hX hZ₁
  have hZ : 0 < Z := by linarith
  let V := fun X E => ind (actualCellInside R H Γ i X E)
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) (rootNegative R) C hf
    (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
  have hq := (arithmeticOrbitShell_signed hC X Z hZ F hF hHM
    (hfin 2 (by decide) (by decide)) V cl).2
  have hconst : quarticBodyCanonicalRatio K * cellShellVolume R H Γ i X Z =
      w * ∑ q, μ.real (F q) * quarticRawCellMain R H Γ i X Z := by
    rw [← quarticBodyRatio_canonical F hF, quarticBodyRatio, tsum_fintype,
      quarticRawCellMain, ← Finset.sum_mul, cellShellVolume]
    dsimp only [w, μ]
    ring
  change |arithmeticOrbitShell hC V cl X Z - _| ≤ _
  rw [hq,hconst,tsum_fintype,← mul_sub,← Finset.sum_sub_distrib]
  simpa only [quarticCellIntegral,dite_eq_left hZ] using h X Z hX hZ₁

theorem arithmeticOrbitShell_cellSample_saving (hi : twistSpecialPrimes H Γ ⊆ i.1.1)
    (cl : ClassGroup (𝓞 K)) :
    UniformShellSaving (fun X Z =>
      arithmeticOrbitShell hC (fun X E => ind (actualCellInside R H Γ i X E)) cl X Z -
        quarticBodyCanonicalRatio K *
          (rawCellSample R H Γ i (chosenContent cl) X (2*Z) -
            rawCellSample R H Γ i (chosenContent cl) X Z)) := by
  have h := arithmeticOrbitShell_cellVolume_saving R H Γ i hR hO hBW hA hP hCut
    C hf hHM hred hI hCohen hIgusa hM hi cl
  have hu := rawCellSample_shell_saving R H Γ i hR hBW.basic hA (chosenContent cl)
  convert h.sub (hu.mul (quarticBodyCanonicalRatio K)) using 1
  funext X Z
  ring

/-- The centered level-two shell estimate for each fixed root-number cell.
The error parameters may depend on the cell and on the finite twist group. -/
theorem cellComparison_two (hW : WeilPGL2Input K) :
    Centered.Comparison hC 2 2 (fun X E => ind (actualCellInside R H Γ i X E)) := by
  let V := fun X E => ind (actualCellInside R H Γ i X E)
  change Centered.Comparison hC 2 2 V
  by_cases hi : twistSpecialPrimes H Γ ⊆ i.1.1
  · let : Fintype (ClassGroup (𝓞 K)) := Fintype.ofFinite _
    have hs := UniformShellSaving.sum Finset.univ _ (arithmeticOrbitShell_cellSample_saving
      R H Γ i hR hO hBW hA hP hCut C hf hHM hred hI hCohen hIgusa hM hi)
    have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) (rootNegative R) C hf
      (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
    obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,h⟩ := hs
    refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,?_⟩
    intro X Z hX hZ
    rw [← difference_eq hC hHM (hfin 2 (by decide) (by decide)),
      ← arithmeticDifference_eq hC hHM (hfin 2 (by decide) (by decide)),
      ← quarticBodyCanonicalRatio_tamagawa hW]
    simpa only [arithmeticDifference, rawCellSample, V] using h X Z hX hZ
  · have hz (X : ℝ) (E : IsoClass K) : V X E = 0 := by
      have he : ¬ actualCellInside R H Γ i X E :=
        fun h => hi (actualCell_special_subset R H Γ i h)
      simp [V,ind,he]
    refine ⟨1/2,0,2,by norm_num,by norm_num,le_rfl,le_rfl,?_⟩
    intro X Z _ _
    simp [Centered.rawDifference,ContentShell.exactWeight,hz]

theorem allCellComparisons_two (hW : WeilPGL2Input K) : Centered.CellComparison R H 2 2 := by
  intro Γ i
  exact cellComparison_two R H Γ i hR hO hBW hA hP hCut C hf hHM hred hI hCohen hIgusa hM hW

end SelmerRank.QuarticComparison
