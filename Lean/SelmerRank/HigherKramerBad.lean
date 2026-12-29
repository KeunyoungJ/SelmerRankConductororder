import SelmerRank.HigherKramerPrimitive
import SelmerRank.HigherKramerParameter
import SelmerRank.HigherKramerOddGood
import SelmerRank.HigherKramerCard

/-! Reduce the remaining Kramer–Tunnell formula to primitive
integral short models and global parameters of order zero or one. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def KramerPrimitiveInput : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p →
      (ordPrime K v a = 0 ∨ ordPrime K v a = 1) →
      (residueCharacteristic v < 5 ∨ localConductorExponent v hC (localEquation v p) ≠ 0) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

theorem kramer_bad_direct (H : KramerPrimitiveInput R) : KramerBadInput R := by
  intro v x y d
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hb
  obtain ⟨a,t,ha,ht⟩ := kramer_small_parameter v d
  obtain ⟨u,p,hp,hu⟩ := kramer_primitive_model v x y hd
  let C : VariableChange (LocalField v) := ⟨u,0,0,0⟩
  let : (localShort x y).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hd)
  have he : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val := by
    intro z hz
    apply h (t.val*z)
    rw [ht,mul_pow,hz,Units.val_mul,Units.val_pow_eq_pow_val]
  have hn : (localEquation v p).Δ ≠ 0 := by
    rw [←hu,variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ u⁻¹.ne_zero) hd
  have hb' : residueCharacteristic v < 5 ∨ localConductorExponent v hC (localEquation v p) ≠ 0 := by
    rw [←hu,localConductorExponent_change]
    exact hb
  have h₁ := H v p a he hn hp ha hb'
  have hc : Nat.card (quadraticNormQuotient d h (localShort x y)) =
      2^quadraticNormDimension (finiteUnitsMap v a) he (localEquation v p) := by
    rw [←kramer_norm_card_change d h (localShort x y) C,kramer_norm_card_scale d _ t h he ht,
      show C • localShort x y = localEquation v p from hu]
    exact kramer_finite_card v _ _ _ hn
  have h₂ := R.change v _ (⟨u,0,0,0⟩ : VariableChange (LocalField v)) hd
  rw [hu] at h₂
  have hT : (localShortTwist x y d).Δ ≠ 0 := by
    have ht' : (localShortTwist x y d).Δ = d.val^6 * (localShort x y).Δ := by
      simp [localShortTwist,localShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
        WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
      ring
    rw [ht']
    exact mul_ne_zero (pow_ne_zero _ d.ne_zero) hd
  have h₃ := R.change v _ (⟨u*t,0,0,0⟩ : VariableChange (LocalField v)) hT
  rw [kramer_twist_normalize v x y d u t _ ht p hu] at h₃
  have h₄ : localDiscUnit v p = u⁻¹^12 * Units.mk0 _ hd := by
    rw [localDiscUnit,dite_eq_left hn]
    apply Units.ext
    rw [Units.val_mk0,←hu,variableChange_Δ]
    rfl
  have h₅ := congrArg (fun z => normBit z (-1 * Units.mk0 _ hd)) ht
  rw [mul_comm _ (finiteUnitsMap v a),normBit_square_mul] at h₅
  rw [quadratic_dimension_of_card d h _ _ hc,h₁,←h₂,←h₃,h₅,h₄,
    mul_left_comm (-1),normBit_mul _ (local_norm_index_dvd v _),normBit_pow_even _ _ 6,zero_add]
  rfl

end SelmerRank.HigherRecord

