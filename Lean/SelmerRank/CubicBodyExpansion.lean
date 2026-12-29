import SelmerRank.CubicBodyCoefficient
import SelmerRank.QuarticBodyExpansion

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.CubicPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]


variable {P D X : Type} (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ)
  (Ω : (P × X) × D → Prop) (u : CubicBodyLabels K c → ℝ)
  (t : CubicBodyLabels K c → P) (p : X)

def cubicRecordPointTerm (y : AdelicVectors K 10)
    (I : NonzeroIntegralIdeal K) (z : CubicRecordCylinders S I c) : ℝ :=
  if cubicRecordResidue S I c y = z.2 ∧ ∃ d, Ω ((cubicRecordParameter S I c t z,p),d)
  then cubicRecordCoefficient a S I c u z else 0

theorem cubicRecordPointTerm_sum (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v) (hc : 6 ≤ c)
    (y : AdelicVectors K 10) (hy : cubicRecordGood y) (I : NonzeroIntegralIdeal K) :
    (∑ᶠ z, cubicRecordPointTerm a S c Ω u t p y I z) =
      if cubicRecordSelected S I y then
        recordDifference (signedRecordWeight S (cubicRecordPlaceWeight a) (cubicBodyAux c Ω u t p) y)
          (idealPrimeSupport I \ S)
      else 0 := by
  let : Finite (RecordSubset I) := Finite.of_equiv _ (recordSubsetEquiv I).symm
  let : Finite (CubicRecordResidues S I c) :=
    twistedResidueTuple_finite (CubicRecordPlaces S I) (cubicRecordOrders S I c) 10
  let r := cubicRecordResidue S I c y
  refine (QuarticPoint.quarticBodySum_prod (A:=RecordSubset I) (B:=CubicRecordResidues S I c)
    (cubicRecordPointTerm a S c Ω u t p y I) r ?_).trans ?_
  · intro z hz
    unfold cubicRecordPointTerm
    exact ite_eq_right (fun h => hz h.1)
  · apply QuarticPoint.quarticBodySum_subsets S I
    intro J
    refine Eq.trans ?_ (cubicRecordSummand_eq a S I c Ω u t p hInv hc y hy J)
    simp only [cubicRecordPointTerm,cubicRecordSummand,r,true_and]

theorem cubicRecord_truncated_at (Y : ℝ) (y : AdelicVectors K 10)
    (f : AdelicVectors K 10 → Finset (FinitePrime K) → ℝ) :
    ternaryCubicDeltaStarData.truncatedWeight S Y f y =
      ternaryCubicDeltaStarData.truncatedWeight S Y (fun _ => f y) y := by
  rw [truncatedWeight,truncatedWeight]

/-- The full signed truncation is a finite sum of genuine transformed
residue cylinder indicators. There is no post-truncation solubility test. -/
theorem cubicRecordPointTerm_expansion (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v) (hc : 6 ≤ c)
    (y : AdelicVectors K 10) (hy : cubicRecordGood y) (Y : ℝ) :
    ternaryCubicDeltaStarData.truncatedWeight S Y
      (signedRecordWeight S (cubicRecordPlaceWeight a) (cubicBodyAux c Ω u t p)) y =
      ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
        ∑ᶠ z, cubicRecordPointTerm a S c Ω u t p y I z := by
  rw [cubicRecord_truncated_at,cubicRecordSelected_indices S Y y hy]
  exact Finset.sum_congr rfl (fun I _ => (cubicRecordPointTerm_sum a S c Ω u t p hInv hc y hy I).symm)

end SelmerRank.CubicPoint
