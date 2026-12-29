import SelmerRank.HigherRawActualFour
import SelmerRank.HigherRawActualFive
import SelmerRank.OneSidedShell
import SelmerRank.HigherPfaffianFisherOrbit

/-! One-sided upper estimates for the unit test and each individual
twist cell, with the finite support chosen after the test is fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison

variable {K : Type} [Field K] [NumberField K] [Fintype (QuadricWeilBeta.Class K)] [Fintype (PfaffianWeilBeta.Class K)]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (D₄ : ∀ q : QuadricWeilBeta.Class K, CoverFour q)
    (D₅ : ∀ q : PfaffianWeilBeta.Class K, CoverFive q)
    (hMattuck : MattuckInput K)
    (hF₄ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hLine₄ : StableLineInput K 4)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hOrbit : FisherFiveOpenOrbit)
    (hF₅ : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N₀)
    (hLine₅ : StableLineInput K 5)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

include H hW hA hR hP hred hI hf hBW D₄ D₅ hMattuck hF₄ hLine₄ hInv hD N₀ hOrbit hF₅ hLine₅ hGood hKT in
theorem relative_rank_of_actual_upper (hKTall : KramerTunnellNonsquare R)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  let T (S : Finset (FinitePrime K)) (c : ClassGroup (𝓞 K)) :=
    (wildPlaces K ∪ contentSupport (chosenContent c)) ∪ S
  have hS (S : Finset (FinitePrime K)) (c : ClassGroup (𝓞 K)) :
      wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T S c :=
    Finset.subset_union_left
  have hB := fisher_five_orbit hInv hOrbit
  have hA' : OpenAITheoremAForFixedExtension K := fixedExtension_of_supportBound hA
  refine relativeRank_of_shells R H hBW.basic hA hR hP hred hI C hf hGood hKT ?_ ?_ ?_ hKTall hK hGM
  · exact actual_unit_upper_five hC (T ∅) hW hA' (hS ∅) hred hI C hf hBW D₅ hMattuck
      hInv hD N₀ hB hF₅ hLine₅ (localRootStability_conductor R hR) hP
  · intro _ G i
    exact actual_cell_upper_four hC (T i.1.1) hW hA' (hS i.1.1) hred hI C hf hBW D₄
      hMattuck hF₄ hLine₄ R H G i hR (fun _ => Finset.subset_union_right)
  · intro _ G i
    exact actual_cell_upper_five hC (T i.1.1) hW hA' (hS i.1.1) hred hI C hf hBW D₅
      hMattuck hInv hD N₀ hB hF₅ hLine₅ R H G i hR (fun _ => Finset.subset_union_right)

end SelmerRank.HigherRecord
