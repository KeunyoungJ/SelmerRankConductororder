import SelmerRank.HigherKramerGoals
import SelmerRank.HigherCubicShear
import SelmerRank.HigherPfaffianRelative
import SelmerRank.QuadricWeilBetaFinite
import SelmerRank.PfaffianWeilBetaFinite

/-! Manuscript endpoints using the proved cubic and Pfaffian
discriminant identities and the finite class types. -/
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
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hM : MattuckInput K) (negative : IsoClass K → Bool)

include hW hA hSt hP hred hI hf hBW hM in
theorem conductor_mean
    (hHM : HasseMinkowskiTernaryInput K)
    (hCohen : CohenQuarticSpecializationInput) (hIgusa : IgusaLocalChangeOfVariablesInput K)
    (h₃ : OrrSL K 2)
    (hF₃ : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hFive : FisherFiveData K)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData hC).family negative) := by
  let : Fintype (QuadricWeilBeta.Class K) := Fintype.ofFinite _
  let : Fintype (PfaffianWeilBeta.Class K) := Fintype.ofFinite _
  exact mean_of_reduction_and_brauer hC hW hA hSt hP hred hI C hf hBW hM negative
    hHM hCohen hIgusa h₃ cubic_discriminant_invariant hF₃ h₂ h₄ h₅ hF₄
    pfaffian_relative hFive hBrauer

end Mean

section Rank
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₅ : OrrSL K 4) (hM : MattuckInput K)
    (hFive : FisherFiveData K)
    (hBrauer : BrauerRestrictionInput K)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hred hI hf hBW h₅ hM hFive hBrauer hGood hKT in
theorem conductor_rank (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal (rootFamily R) := by
  let : Fintype (PfaffianWeilBeta.Class K) := Fintype.ofFinite _
  exact rank_of_local_parity R H hW hA hR hP hred hI C hf hBW h₅ hM pfaffian_relative
    hFive hBrauer hGood hKT hSha hpar

end Rank

section Relative
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hMattuck : MattuckInput K)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hFive : FisherFiveData K)
    (hBrauer : BrauerRestrictionInput K)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hred hI hf hBW h₂ h₄ h₅ hMattuck hF₄ hFive hBrauer hGood hKT in
theorem conductor_relative_rank (hArch : KramerTunnellArchInput K)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  let : Fintype (QuadricWeilBeta.Class K) := Fintype.ofFinite _
  let : Fintype (PfaffianWeilBeta.Class K) := Fintype.ofFinite _
  exact relative_rank_of_local_parity R H hW hA hR hP hred hI C hf hBW h₂ h₄ h₅ hMattuck
    hF₄ pfaffian_relative hFive hBrauer hGood hKT hArch hK hGM

end Relative

end SelmerRank.HigherRecord
