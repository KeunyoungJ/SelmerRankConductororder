import SelmerRank.QuarticActiveWeight
import SelmerRank.QuarticNormalizedTwistedLattice
import SelmerRank.RepresentationTwistedHaar

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField MeasureTheory Filter Set SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The true finite-place product, including solubility and chosen
content, has the signed-record Haar tail on the standard completed
coefficient lattice. -/
theorem quarticActualRecordWeight_tail (a : IntegralContent K) (Y : ℝ) (hY : 0<Y)
    (Ψ : AdelicVectors K 5→Finset (FinitePrime K)→ℝ) (hΨ : ∀ x J,|Ψ x J|≤1)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    let S := primes.val
    let D := quarticDeltaStarData
    (∫⁻ x,ENNReal.ofReal |quarticFullVectorWeight a x*Ψ x (S∪D.activePrimes S x)-
      D.truncatedWeight S Y (signedRecordWeight S (quarticRecordPlaceWeight a) Ψ) x| ∂vectorLaw K 5)≤
      ENNReal.ofReal ((∑' I,D.weightedRecordMass S I)/Y^(1/24:ℝ)) := by
  dsimp only
  let S := primes.val
  let D := quarticDeltaStarData
  have he : (∫⁻ x,ENNReal.ofReal |quarticFullVectorWeight a x*Ψ x (S∪D.activePrimes S x)-
      D.truncatedWeight S Y (signedRecordWeight S (quarticRecordPlaceWeight a) Ψ) x| ∂vectorLaw K 5)=
      ∫⁻ x,ENNReal.ofReal |(∏ v ∈ S∪D.activePrimes S x,quarticRecordPlaceWeight a x v)*
        Ψ x (S∪D.activePrimes S x)-D.truncatedWeight S Y (signedRecordWeight S (quarticRecordPlaceWeight a) Ψ) x|
        ∂vectorLaw K 5 := by
    apply lintegral_congr_ae
    filter_upwards [D.record_ae (K:=K) (by decide) (by decide)] with x hx
    rw [quarticFullVectorWeight_eq_active a x hx.1 hx.2 primes]
  rw [he]
  have H := D.actualRecordWeight_tail S (by decide) (by decide) Y hY _ Ψ (quarticRecordPlaceWeight_abs a) hΨ
  norm_num at H
  exact H

theorem quarticActualRecordWeight_twisted_tail (a : IntegralContent K) (q : QuarticAdelicClass K)
    (Y : ℝ) (hY : 0<Y) (Ψ : AdelicVectors K 5→Finset (FinitePrime K)→ℝ) (hΨ : ∀ x J,|Ψ x J|≤1)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    let S := primes.val
    let D := quarticDeltaStarData
    let β := quarticNormalizedVectorChange q
    (∫⁻ z,ENNReal.ofReal |quarticFullVectorWeight a ((twistedVectorEquiv β).symm z)*
      Ψ ((twistedVectorEquiv β).symm z) (S∪D.activePrimes S ((twistedVectorEquiv β).symm z))-
      D.truncatedWeight S Y (signedRecordWeight S (quarticRecordPlaceWeight a) Ψ)
        ((twistedVectorEquiv β).symm z)| ∂twistedVectorLaw β)≤
      ENNReal.ofReal ((∑' I,D.weightedRecordMass S I)/Y^(1/24:ℝ)) := by
  dsimp only
  rw [twistedVectorLaw_integral]
  simp only [MeasurableEquiv.symm_apply_apply]
  exact quarticActualRecordWeight_tail a Y hY Ψ hΨ primes


end SelmerRank
