import SelmerRank.HigherQuadricTransport
import SelmerRank.HigherPfaffianTransport

/-! Unconditional solubility precision on the integral level-four
lattice, and its level-five counterpart with the Fisher invariant
inputs. These bounds enter the local record weights directly. -/
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

theorem local_four_precision (a : IntegralContent K) :
    ∃ c : ℕ, 0 < c ∧ ∀ (S T : Finset (FinitePrime K)) (x y : AdelicVectors K 20) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (quadricDeltaStarData.selectedIdeal S x T) →
      quadricDeltaStarData.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v)
        (recordPrecisionOrder S (quadricDeltaStarData.selectedIdeal S x T) c v) →
      localFour v a (x v) = localFour v a (y v) :=
  four_precision a 4 soluble_precision_four

theorem local_five_precision (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (a : IntegralContent K) :
    ∃ c : ℕ, 0 < c ∧ ∀ (S T : Finset (FinitePrime K)) (x y : AdelicVectors K 50) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) →
      (pfaffianScaledDiscriminantData hD).eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v)
        (recordPrecisionOrder S ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) c v) →
      localFive v hD N₀ a (x v) = localFive v hD N₀ a (y v) :=
  five_precision hInv hD N₀ a 4 (soluble_precision_five hInv hD)

end SelmerRank.HigherRecord
