import SelmerRank.HigherSignedIncrement
import SelmerRank.HigherSignedFive
import SelmerRank.HigherOrrCover
import SelmerRank.HigherPfaffianFisherOrbit

/-! Unit and fixed twist cell comparisons at level five. The support
is enlarged only after the cell has been fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized WeilPairAdmissible QuarticPoint HigherLocalComparison
variable {K : Type} [Field K] [NumberField K] [Fintype (PfaffianWeilBeta.Class K)]
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (D : ∀ q : PfaffianWeilBeta.Class K, CoverFive q)
    (hMattuck : MattuckInput K)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hOrbit : FisherFiveOpenOrbit)
    (hF : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N₀)
    (hLine : StableLineInput K 5)

include hW hA hSt hP hred hI hf hBW D hMattuck hInv hD N₀ hOrbit hF hLine in
theorem unit_increment_five (negative : IsoClass K → Bool) :
    IncrementComparison ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) 5 (fun _ _ => 1) := by
  apply signed_increment hC hred hI C hf negative _ 5 _ (by decide) (by decide)
    (fun _ _ => by norm_num)
  norm_num
  exact unit_signed_five hC (fun c => wildPlaces K ∪ contentSupport (chosenContent c))
    hW (fixedExtension_of_supportBound hA) (fun _ => Finset.Subset.refl _) hred hI C hf hBW D
    hMattuck hInv hD N₀ (fisher_five_orbit hInv hOrbit) hF hLine hSt hP

include hW hA hSt hP hred hI hf hBW D hMattuck hInv hD N₀ hOrbit hF hLine in
theorem cell_increment_five (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) :
    CellComparison R H (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)) 5 := by
  intro Γ i
  apply signed_increment hC hred hI C hf (rootNegative R) _ 5 _ (by decide) (by decide)
    (fun _ _ => by unfold ind; split <;> norm_num)
  norm_num
  exact cell_signed_five hC (fun c => (wildPlaces K ∪ contentSupport (chosenContent c)) ∪ i.1.1)
    hW (fixedExtension_of_supportBound hA) (fun _ => Finset.subset_union_left) hred hI C hf hBW D
    hMattuck hInv hD N₀ (fisher_five_orbit hInv hOrbit) hF hLine hSt hP R H Γ i hR (fun _ => Finset.subset_union_right)

end SelmerRank.HigherRecord
