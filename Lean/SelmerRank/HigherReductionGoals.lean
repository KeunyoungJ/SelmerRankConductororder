import SelmerRank.HigherOrrGoals
import SelmerRank.HigherOrrProjectiveCover
import SelmerRank.HigherBrauerLine
import SelmerRank.HigherFisherDiscriminant

/-! Specialize the three manuscript goals to the published reduction
and Brauer inputs, using one set of degree-five invariants. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison

section Mean
variable {K : Type} [Field K] [NumberField K] [Fintype (QuadricWeilBeta.Class K)] [Fintype (PfaffianWeilBeta.Class K)]
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hM : MattuckInput K) (negative : IsoClass K → Bool)

include hW hA hSt hP hred hI hf hBW hM in
theorem mean_of_reduction_and_brauer
    (hHM : HasseMinkowskiTernaryInput K)
    (hCohen : CohenQuarticSpecializationInput) (hIgusa : IgusaLocalChangeOfVariablesInput K)
    (h₃ : OrrSL K 2)
    (hInv₃ : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hF₃ : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hInv : FisherPfaffianRelativeInvariantInput) (hFive : FisherFiveData K)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData hC).family negative) := by
  obtain ⟨hD,hOrbit,N₀,hF⟩ := fisher_five_data hInv hFive
  exact mean_of_orr_sl hC hW hA hSt hP hred hI C hf hBW hM negative
    (orr_projective_two h₂) hHM hCohen hIgusa (orr_projective_three h₃) hInv₃ hF₃
    h₂ h₄ h₅ hF₄ (stable_line_of_brauer (by decide) hBrauer)
    hInv hD N₀ hOrbit hF (stable_line_of_brauer (by decide) hBrauer)

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K] [Fintype (PfaffianWeilBeta.Class K)]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₅ : OrrSL K 4) (hM : MattuckInput K)
    (hInv : FisherPfaffianRelativeInvariantInput) (hFive : FisherFiveData K)
    (hBrauer : BrauerRestrictionInput K)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

include H hW hA hR hP hred hI hf hBW h₅ hM hInv hFive hBrauer hGood hKT in
theorem rank_of_reduction_and_brauer (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  obtain ⟨hD,hOrbit,N₀,hF⟩ := fisher_five_data hInv hFive
  exact rank_of_orr_sl R H hW hA hR hP hred hI C hf hBW h₅ hM hInv hD N₀ hOrbit hF
    (stable_line_of_brauer (by decide) hBrauer) hGood hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K] [Fintype (QuadricWeilBeta.Class K)] [Fintype (PfaffianWeilBeta.Class K)]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hMattuck : MattuckInput K)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hInv : FisherPfaffianRelativeInvariantInput) (hFive : FisherFiveData K)
    (hBrauer : BrauerRestrictionInput K)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

include H hW hA hR hP hred hI hf hBW h₂ h₄ h₅ hMattuck hF₄ hInv hFive hBrauer hGood hKT in
theorem relative_rank_of_reduction_and_brauer (hKTall : KramerTunnellNonsquare R)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  obtain ⟨hD,hOrbit,N₀,hF⟩ := fisher_five_data hInv hFive
  exact relative_rank_of_orr_sl R H hW hA hR hP hred hI C hf hBW h₂ h₄ h₅ hMattuck
    hF₄ (stable_line_of_brauer (by decide) hBrauer) hInv hD N₀ hOrbit hF
    (stable_line_of_brauer (by decide) hBrauer) hGood hKT hKTall hK hGM

end Relative

end SelmerRank.HigherRecord
