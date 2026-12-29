import SelmerRank.HigherKramerPairOrder
import SelmerRank.HigherKramerOddBit

/-! For two nonsquare factors the odd discriminant bit cancels
the norm dimension, so only equality of the two root bits is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def TamePairEquality : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ) (r : LocalField v),
    TameRamifiedDatum hC v p a r →
    (∀ z : LocalField v, z^2 ≠ -3*r^2-4*(p.1:LocalField v)) →
    (∀ z : LocalField v, z^2 ≠ 3*r^2+(p.1:LocalField v)) →
    (completionOrder v (-3*r^2-4*(p.1:LocalField v)) = 1 ∨
      completionOrder v (-3*r^2-4*(p.1:LocalField v)) = 3) →
    R.bit v (localTwistEquation v a p) = R.bit v (localEquation v p)

theorem kramer_pair_equality (hL : TamePairEquality R) : TamePairSign R := by
  intro v p a r hd hD hC'
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  let D := -3*r^2-4*(p.1:F)
  let C := 3*r^2+(p.1:F)
  have hn : D ≠ 0 := fun e => hD 0 (by rw [zero_pow (by decide)]; exact e.symm)
  have hu : C ≠ 0 := fun e => hC' 0 (by rw [zero_pow (by decide)]; exact e.symm)
  let u := Units.mk0 (4*C) (mul_ne_zero (by norm_num) hu)
  let z := Units.mk0 D hn
  have h₁ : -1 * localDiscUnit v p = -z*u^2 := by
    apply Units.ext
    rw [Units.val_mul,Units.val_neg,Units.val_mul,Units.val_neg,Units.val_pow_eq_pow_val,
      localDiscUnit,dite_eq_left hd.1,Units.val_mk0,localEquation_disc,localDiscriminant]
    change -(1:F)*(-(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2)) = -D*(4*C)^2
    have hr : r^3+(p.1:F)*r+(p.2:F) = 0 := hd.2.2.2.2.2.1
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    unfold C D
    ring
  have h₂ := kramer_pair_order v p a r hd hD hC'
  have h₃ : ¬ (2:ℤ) ∣ completionOrder v z.val := by
    change ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:F))
    omega
  rw [hL v p a r hd hD hC' h₂, h₁,normBit_mul_square_right _ (hilbert_finite_index_dvd v a),
    kramer_odd_discriminant_bit v (kramer_tame_six v hd.2.2.2.1) a hd.2.2.1 z h₃]
  rw [show ∀ b : ZMod 2, b+b = 0 by decide,zero_add]
  rfl

end SelmerRank.HigherRecord

