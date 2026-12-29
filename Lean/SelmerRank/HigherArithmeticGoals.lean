import SelmerRank.HigherManuscriptGoals
import SelmerRank.HigherQuadricPolynomial
import SelmerRank.HigherFisherFormula
import SelmerRank.HigherAbsoluteHeight

/-! Use the residue model formulation of Fisher–Sills and the
geometric section with its two integral invariants. -/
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
theorem mean_of_fisher_formula
    (hHM : HasseMinkowskiTernaryInput K)
    (hCohen : CohenQuarticSpecializationInput) (hIgusa : IgusaLocalChangeOfVariablesInput K)
    (h₃ : OrrSL K 2)
    (hF₃ : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsModel (LocalResidue v))
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData hC).family negative) := by
  exact conductor_mean hC hW (support_bound_of_absolute hA) hSt hP hred hI C hf hBW hM negative
    hHM hCohen hIgusa h₃ hF₃ h₂ h₄ h₅ (fun v hv => fisher_sills_model (hF₄ v hv))
    (fisher_formula_data hFive) hBrauer

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : AbsolutePointHeightBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₅ : OrrSL K 4) (hM : MattuckInput K)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hred hI hf hBW h₅ hM hFive hBrauer hGood hKT in
theorem rank_of_fisher_formula (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  exact conductor_rank R H hW (support_bound_of_absolute hA) hR hP hred hI C hf hBW h₅ hM
    (fisher_formula_data hFive) hBrauer hGood hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : AbsolutePointHeightBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hMattuck : MattuckInput K)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsModel (LocalResidue v))
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hred hI hf hBW h₂ h₄ h₅ hMattuck hF₄ hFive hBrauer hGood hKT in
theorem relative_rank_of_fisher_formula (hArch : KramerTunnellArchInput K)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact conductor_relative_rank R H hW (support_bound_of_absolute hA) hR hP hred hI C hf hBW
    h₂ h₄ h₅ hMattuck (fun v hv => fisher_sills_model (hF₄ v hv))
    (fisher_formula_data hFive) hBrauer hGood hKT hArch hK hGM

end Relative


end SelmerRank.HigherRecord
