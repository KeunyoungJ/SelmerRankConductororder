import SelmerRank.HigherKramerWildRemaining
import SelmerRank.HigherKramerGoodDimension
import SelmerRank.HigherKramerThreeDimension

/-! The only remaining odd wild unramified cases have conductor exponent one or two. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def WildOddSmallDimension (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p → ordPrime K v a = 0 →
      residueCharacteristic v = 3 → (2:LocalResidue v) ≠ 0 →
      localValuation v (localEquation v p).Δ ≠ 1 →
      (localConductorExponent v hC (localEquation v p) = 1 ∨
        localConductorExponent v hC (localEquation v p) = 2) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        (localConductorExponent v hC (localEquation v p) : ZMod 2) +
        (completionOrder v (localEquation v p).Δ : ZMod 2)

theorem kramer_odd_small (hC : LocalConductorInput K)
    (H : WildOddSmallDimension hC) : WildOddDimension hC := by
  intro v p a
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp ha hv h₂ hg
  have h₃ : residueCharacteristic v = 3 := by
    have hi := residueCharacteristic_prime v
    have ht : residueCharacteristic v ≠ 2 := fun e => h₂ (by
      exact_mod_cast (ringChar.spec (LocalResidue v) 2).mpr
        (show residueCharacteristic v ∣ 2 by rw [e]))
    interval_cases ht' : residueCharacteristic v <;> simp_all <;> norm_num at hi
  have hu : localValuation v (finiteUnitsMap v a).val = 1 := by
    change localValuation v (algebraMap K F a.val) = 1
    rw [localValuation_algebraMap_exp v a.ne_zero,coeffOrder_unit,ha,neg_zero,WithZero.exp_zero]
  by_cases hz : localConductorExponent v hC (localEquation v p) = 0
  · exact kramer_good_dimension v hC h₂ _ h hu _ hd hz
  by_cases ht : 2 < localConductorExponent v hC (localEquation v p)
  · exact kramer_three_dimension v hC h₃ h₂ _ h p hd ht
  exact H v p a h hd hp ha h₃ h₂ hg (by omega)

end SelmerRank.HigherRecord

