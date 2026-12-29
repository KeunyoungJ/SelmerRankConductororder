import SelmerRank.CubicBodyWeight
import SelmerRank.RepresentationTwistedHaar

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField MeasureTheory Filter Set SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem cubicRecordPlaceWeight_abs (a : IntegralContent K) (x : AdelicVectors K 10) (v : FinitePrime K) :
    |cubicRecordPlaceWeight a x v| ≤ 1 := by
  have h := cubicVectorPlaceWeight_mem_Icc v a (x v)
  exact (abs_of_nonneg h.1).trans_le h.2

variable (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))

include hInv hs

/-- The true finite-place product, including solubility and chosen
content, has the signed-record Haar tail on the standard completed
coefficient lattice. -/
theorem cubicActualRecordWeight_tail (a : IntegralContent K) (Y : ℝ) (hY : 0<Y)
    (Ψ : AdelicVectors K 10→Finset (FinitePrime K)→ℝ) (hΨ : ∀ x J,|Ψ x J|≤1)
    (S : Finset (FinitePrime K)) (hS : quarticWeightExceptionalPlaces a ⊆ S) :
    let D := ternaryCubicDeltaStarData
    (∫⁻ x,ENNReal.ofReal |cubicFullVectorWeight a x*Ψ x (S∪D.activePrimes S x)-
      D.truncatedWeight S Y (signedRecordWeight S (cubicRecordPlaceWeight a) Ψ) x| ∂vectorLaw K 10)≤
      ENNReal.ofReal ((∑' I,D.weightedRecordMass S I)/Y^(1/48:ℝ)) := by
  dsimp only
  let D := ternaryCubicDeltaStarData
  have he : (∫⁻ x,ENNReal.ofReal |cubicFullVectorWeight a x*Ψ x (S∪D.activePrimes S x)-
      D.truncatedWeight S Y (signedRecordWeight S (cubicRecordPlaceWeight a) Ψ) x| ∂vectorLaw K 10)=
      ∫⁻ x,ENNReal.ofReal |(∏ v ∈ S∪D.activePrimes S x,cubicRecordPlaceWeight a x v)*
        Ψ x (S∪D.activePrimes S x)-D.truncatedWeight S Y (signedRecordWeight S (cubicRecordPlaceWeight a) Ψ) x|
        ∂vectorLaw K 10 := by
    apply lintegral_congr_ae
    filter_upwards [D.record_ae (K:=K) (by decide) (by decide)] with x hx
    rw [cubicFullVectorWeight_eq_active hInv hs a x hx.1 hx.2 S hS]
  rw [he]
  have H := D.actualRecordWeight_tail S (by decide) (by decide) Y hY _ Ψ (cubicRecordPlaceWeight_abs a) hΨ
  norm_num at H
  exact H

theorem cubicActualRecordWeight_twisted_tail (a : IntegralContent K) (q : CubicAdelicClass K)
    (Y : ℝ) (hY : 0<Y) (Ψ : AdelicVectors K 10→Finset (FinitePrime K)→ℝ) (hΨ : ∀ x J,|Ψ x J|≤1)
    (S : Finset (FinitePrime K)) (hS : quarticWeightExceptionalPlaces a ⊆ S) :
    let D := ternaryCubicDeltaStarData
    let β := cubicNormalizedVectorChange q
    (∫⁻ z,ENNReal.ofReal |cubicFullVectorWeight a ((twistedVectorEquiv β).symm z)*
      Ψ ((twistedVectorEquiv β).symm z) (S∪D.activePrimes S ((twistedVectorEquiv β).symm z))-
      D.truncatedWeight S Y (signedRecordWeight S (cubicRecordPlaceWeight a) Ψ)
        ((twistedVectorEquiv β).symm z)| ∂twistedVectorLaw β)≤
      ENNReal.ofReal ((∑' I,D.weightedRecordMass S I)/Y^(1/48:ℝ)) := by
  dsimp only
  rw [twistedVectorLaw_integral]
  simp only [MeasurableEquiv.symm_apply_apply]
  exact cubicActualRecordWeight_tail hInv hs a Y hY Ψ hΨ S hS



theorem cubicBodyVector_signed (a : IntegralContent K) (q : CubicAdelicClass K)
    (x : CubicBodyPoint q) (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (S : Finset (FinitePrime K)) (hS : quarticWeightExceptionalPlaces a ⊆ S)
    (Ψ : AdelicVectors K 10 → Finset (FinitePrime K) → ℝ) :
    let y := cubicBodyVector q x
    let A := ternaryCubicDeltaStarData.activePrimes S y
    signedRecordWeight S (cubicRecordPlaceWeight a) Ψ y A =
      (if contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K) ∧
        ∀ v, (cubicAdelicModel x.val v).HasPoint then cubicAdelicLocalWeight x.val else 0) * Ψ y (S ∪ A) := by
  obtain ⟨hn,hf⟩ := cubicBodyVector_record q x hInv hd
  dsimp only
  rw [ternaryCubicDeltaStarData.signedRecordWeight_full,←cubicBodyVector_weight hInv hs a q x hd,
    cubicFullVectorWeight_eq_active hInv hs a _ hn hf S hS]

end SelmerRank
