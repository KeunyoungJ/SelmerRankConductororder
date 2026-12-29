import SelmerRank.HigherSignedIncrement
import SelmerRank.HigherSignedFour
import SelmerRank.HigherOrrCover

/-! Unit and fixed twist cell comparisons at level four. The support
is enlarged only after the cell has been fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized WeilPairAdmissible QuarticPoint HigherLocalComparison
variable {K : Type} [Field K] [NumberField K] [Fintype (QuadricWeilBeta.Class K)]
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (D : ∀ q : QuadricWeilBeta.Class K, CoverFour q)
    (hMattuck : MattuckInput K)
    (hF : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSillsQuadricSmoothPoint (LocalResidue v))
    (hLine : StableLineInput K 4)

include hW hA hSt hP hred hI hf hBW D hMattuck hF hLine in
theorem unit_increment_four (negative : IsoClass K → Bool) :
    IncrementComparison ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) 4 (fun _ _ => 1) := by
  apply signed_increment hC hred hI C hf negative _ 4 _ (by decide) (by decide)
    (fun _ _ => by norm_num)
  norm_num
  exact unit_signed_four hC (fun c => wildPlaces K ∪ contentSupport (chosenContent c))
    hW (fixedExtension_of_supportBound hA) (fun _ => Finset.Subset.refl _) hred hI C hf hBW D
    hMattuck hF hLine hSt hP

include hW hA hSt hP hred hI hf hBW D hMattuck hF hLine in
theorem cell_increment_four (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) :
    CellComparison R H (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)) 4 := by
  intro Γ i
  apply signed_increment hC hred hI C hf (rootNegative R) _ 4 _ (by decide) (by decide)
    (fun _ _ => by unfold ind; split <;> norm_num)
  norm_num
  exact cell_signed_four hC (fun c => (wildPlaces K ∪ contentSupport (chosenContent c)) ∪ i.1.1)
    hW (fixedExtension_of_supportBound hA) (fun _ => Finset.subset_union_left) hred hI C hf hBW D
    hMattuck hF hLine hSt hP R H Γ i hR (fun _ => Finset.subset_union_right)

end SelmerRank.HigherRecord
