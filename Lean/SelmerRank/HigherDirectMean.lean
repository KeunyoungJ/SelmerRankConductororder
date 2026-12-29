import SelmerRank.HigherDirectGoals
import SelmerRank.HigherDirectUnit

/-! The mean increment comparisons with the explicit rational-root bound
and local change of variables. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison


section Mean
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : AbsolutePointHeightBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hM : MattuckInput K) (negative : IsoClass K → Bool)

include hW hA hSt hP hred hI hf hBW hM in
theorem mean_of_direct_quartics
    (hHM : HasseMinkowskiTernaryInput K)
    (h₃ : OrrSL K 2)
    (hF₃ : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData hC).family negative) := by
  let : Fintype (QuadricWeilBeta.Class K) := Fintype.ofFinite _
  let : Fintype (PfaffianWeilBeta.Class K) := Fintype.ofFinite _
  obtain ⟨hD,hOrbit,N₀,hF⟩ := fisher_five_data pfaffian_relative (fisher_formula_data hFive)
  obtain ⟨⟨D₄⟩,⟨D₅⟩⟩ := orr_covers
    (orr_single_of_sl h₂ (by decide) (by decide))
    (orr_single_of_sl h₄ (by decide) (by decide))
    (orr_single_of_sl h₅ (by decide) (by decide))
  have hA' : ClosedPointSupportBound K := support_bound_of_absolute hA
  have hLine₄ := stable_line_of_brauer (d:=4) (by decide) hBrauer
  have hLine₅ := stable_line_of_brauer (d:=5) (by decide) hBrauer
  have hO₂ := orr_projective_two h₂
  have hO₃ := orr_projective_three h₃
  have hInv₃ := cubic_discriminant_invariant (K:=K)
  have hInv := pfaffian_relative
  have hF₅ := hF
  apply actualMeanGoal_of_shells_actualMultiplication hBW.basic (fixedExtension_of_supportBound hA')
    hC hSt hP hred hI C hf negative
  intro m hm hm'
  interval_cases m
  · exact unit_increment_two_direct hC hW hA' hSt hP hred hI C hf hBW hM negative hO₂ hHM
  · exact unit_increment_three hC hW hA' hSt hP hred hI C hf hBW hM negative hO₃ hInv₃ hF₃
  · exact unit_increment_four_direct hC hW hA' hSt hP hred hI C hf hBW D₄ hM hLine₄ negative
  · exact unit_increment_five hC hW hA' hSt hP hred hI C hf hBW D₅ hM
      hInv hD N₀ hOrbit hF₅ hLine₅ negative

end Mean

end SelmerRank.HigherRecord
