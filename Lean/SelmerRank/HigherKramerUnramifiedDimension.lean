import SelmerRank.HigherKramerUnramifiedBit
import SelmerRank.HigherKramerBad
import SelmerRank.HigherKramerRootTwist

/-! In the remaining unramified tame case only a comparison of
the point norm index with the conductor and discriminant is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def TameUnramifiedDimension (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p →
      ordPrime K v a = 0 → 5 ≤ residueCharacteristic v →
      localConductorExponent v hC (localEquation v p) ≠ 0 →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        (localConductorExponent v hC (localEquation v p) : ZMod 2) +
          (completionOrder v (localEquation v p).Δ : ZMod 2)

def KramerWildOrRamified : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p →
      (ordPrime K v a = 0 ∨ ordPrime K v a = 1) →
      (residueCharacteristic v < 5 ∨
        (ordPrime K v a = 1 ∧ localConductorExponent v hC (localEquation v p) ≠ 0)) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

theorem kramer_primitive_direct (hR : LocalBadSignStability R)
    (hU : TameUnramifiedDimension hC) (hB : KramerWildOrRamified R) :
    KramerPrimitiveInput R := by
  intro v p a
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp ha hc
  by_cases he : residueCharacteristic v < 5 ∨
      (ordPrime K v a = 1 ∧ localConductorExponent v hC (localEquation v p) ≠ 0)
  · exact hB v p a h hd hp ha he
  push Not at he
  have hn := hc.resolve_left (not_lt.mpr he.1)
  have h₀ := ha.resolve_right fun hh => hn (he.2 hh)
  have hv := kramer_tame_six v he.1
  have h₂ : (2:ℤ) ∣ ordPrime K v a := h₀ ▸ dvd_zero _
  have hr := kramer_root_unramified v R hR a hv h₂ p.1 p.2 hd
  have hπ := kramer_unramified_uniformizer v hv a h₂ h
  rw [finiteHilbertBit,hπ,mul_one] at hr
  have h₁ : normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p) =
        (completionOrder v (localEquation v p).Δ : ZMod 2) := by
    rw [kramer_unramified_bit v hv a h₂,hπ,mul_one,localDiscUnit,dite_eq_left hd,
      Units.val_mul,Units.val_neg,Units.val_one,neg_mul,one_mul,Units.val_mk0,completionOrder,
      (localValuation v).map_neg]
    rfl
  rw [hU v p a h hd hp h₀ he.1 hn,h₁]
  exact congrArg (· + _) hr.symm

end SelmerRank.HigherRecord

