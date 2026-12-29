import SelmerRank.HigherVKSpacing
import SelmerRank.HigherSeriesRelative
import SelmerRank.HigherDirectGoals

/-! Relative rank under the fixed-field diagonal inequality and its
comparison hypotheses. The analysis uses only marked series convergence. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison

section Relative
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : DiagonalVojta K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hMattuck : MattuckInput K)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hred hI hf hBW h₂ h₄ h₅ hMattuck hFive hBrauer hGood hKT in
theorem relative_rank_of_fisher_formula_of_VK (hArch : KramerTunnellArchInput K)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  let : Fintype (QuadricWeilBeta.Class K) := Fintype.ofFinite _
  let : Fintype (PfaffianWeilBeta.Class K) := Fintype.ofFinite _
  obtain ⟨hD,hOrbit,N₀,hF₅⟩ := fisher_five_data pfaffian_relative (fisher_formula_data hFive)
  obtain ⟨⟨D₄⟩,⟨D₅⟩⟩ := orr_covers
    (orr_single_of_sl h₂ (by decide) (by decide))
    (orr_single_of_sl h₄ (by decide) (by decide))
    (orr_single_of_sl h₅ (by decide) (by decide))
  have hA₀ := marked_series_of_VK hA
  have hLine₄ := stable_line_of_brauer (d:=4) (by decide) hBrauer
  have hLine₅ := stable_line_of_brauer (d:=5) (by decide) hBrauer
  have hInv := pfaffian_relative
  have hKTall := kramer_of_local R hKT hArch
  have hKTgood := kramer_good_of_local R hKT
  exact relative_rank_of_actual_upper_series R H hW hA₀ hR hP hred hI C hf hBW D₄ D₅
    hMattuck hLine₄ hInv hD N₀ hOrbit hF₅ hLine₅ hGood hKTgood hKTall hK hGM

end Relative

end SelmerRank.HigherRecord
