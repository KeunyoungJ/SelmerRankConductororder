import SelmerRank.HigherKramerWildResidual
import SelmerRank.HigherKramerOddNoTorsion

/-! At odd wild places an unramified twist reduces to a
comparison of the norm parity with conductor and discriminant. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def KramerWildRemaining : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p →
      (ordPrime K v a = 0 ∨ ordPrime K v a = 1) → residueCharacteristic v < 5 →
      ((2:LocalResidue v) = 0 ∨ localValuation v (localEquation v p).Δ ≠ 1) →
      ((2:LocalResidue v) = 0 ∨ ordPrime K v a = 1) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

def WildOddDimension (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p → ordPrime K v a = 0 →
      residueCharacteristic v < 5 → (2:LocalResidue v) ≠ 0 →
      localValuation v (localEquation v p).Δ ≠ 1 →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        (localConductorExponent v hC (localEquation v p) : ZMod 2) +
        (completionOrder v (localEquation v p).Δ : ZMod 2)

theorem kramer_wild_remaining (hR : LocalBadSignStability R)
    (hW : KramerWildRemaining R) (hU : WildOddDimension hC) : KramerWildResidual R := by
  intro v p a
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp he hv h₁
  by_cases h₂ : (2:LocalResidue v) = 0 ∨ ordPrime K v a = 1
  · exact hW v p a h hd hp he hv h₁ h₂
  push Not at h₂
  have ha := he.resolve_right h₂.2
  have hz := h₁.resolve_left h₂.1
  have hr := kramer_odd_root_unramified v R hR a h₂.1 ha p.1 p.2 hd
  have hπ := kramer_odd_uniformizer v h₂.1 a ha h
  rw [finiteHilbertBit,hπ,mul_one] at hr
  have h₃ : normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p) =
        (completionOrder v (localEquation v p).Δ : ZMod 2) := by
    rw [kramer_odd_unramified_bit v h₂.1 a ha,hπ,mul_one,localDiscUnit,dite_eq_left hd,
      Units.val_mul,Units.val_neg,Units.val_one,neg_mul,one_mul,Units.val_mk0,completionOrder,
      (localValuation v).map_neg]
    rfl
  rw [hU v p a h hd hp ha hv h₂.1 hz,h₃]
  exact congrArg (· + _) hr.symm

end SelmerRank.HigherRecord

