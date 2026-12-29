import SelmerRank.SelectedRecordPrecision
import SelmerRank.CubicSmoothPrecision

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The same selected ideal and precision control the actual full
and smooth level-three admissible projective coset sets. -/
theorem cubic_selectedRecord_cosets (S T : Finset (FinitePrime K))
    (x y : HomogeneousDiscriminant.AdelicVectors K 10)
    (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (hv : v∈S∪idealPrimeSupport (ternaryCubicDeltaStarData.selectedIdeal S x T))
    (hx : ternaryCubicDeltaStarData.eval (x v)≠0)
    (he : localVectorCongruent v (x v) (y v)
      (recordPrecisionOrder S (ternaryCubicDeltaStarData.selectedIdeal S x T) 6 v)) :
    let f := TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ x v)
    let h := TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ y v)
    admissibleCubicCosets v f=admissibleCubicCosets v h ∧
      smoothAdmissibleCubicCosets v f=smoothAdmissibleCubicCosets v h := by
  let f := TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ x v)
  let h := TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ y v)
  let j := recordPrecisionOrder S (ternaryCubicDeltaStarData.selectedIdeal S x T) 6 v
  have hf : f.IsLocalIntegral v := by
    intro i
    change localValuation v ((TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ x v)).coordinates i)≤1
    rw [TernaryCubic.coordinates_ofCoordinates]
    exact (x v i).property
  have hh : h.IsLocalIntegral v := by
    intro i
    change localValuation v ((TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ y v)).coordinates i)≤1
    rw [TernaryCubic.coordinates_ofCoordinates]
    exact (y v i).property
  have ha : f.localIntegralCoeffs v hf=x v := by
    funext i
    apply Subtype.ext
    change (TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ x v)).coordinates i=(x v i:LocalField v)
    rw [TernaryCubic.coordinates_ofCoordinates]
    rfl
  rw [ternaryCubicDeltaStar_eval] at hx
  obtain ⟨hconst,hdisc⟩ := mul_ne_zero_iff.mp hx
  have hd : f.discriminant v≠0 := by
    rw [←f.localIntegralDiscriminant_map v hf,ha]
    exact fun hz=>hdisc (Subtype.ext hz)
  have hj : 6*(localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))+1)≤j := by
    rw [ha,show j=_ from ternaryCubicDeltaStarData.selectedRecord_precision S T x 6 v hv,
      ternaryCubicDeltaStar_eval,localNatOrder_mul_of_ne_zero v _ _ hconst hdisc]
    omega
  have hco : f.LocalCongruent v h j := by
    intro i
    change localValuation v
      ((TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ x v)).coordinates i-
       (TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ y v)).coordinates i)≤_
    rw [TernaryCubic.coordinates_ofCoordinates,TernaryCubic.coordinates_ofCoordinates]
    exact he i
  exact ⟨admissibleCubicCosets_eq_of_congruent v hInv f h hf hh hd j hj hco,
    smoothAdmissibleCubicCosets_eq_of_congruent v hInv f h hf hh hd j hj hco⟩

end SelmerRank
