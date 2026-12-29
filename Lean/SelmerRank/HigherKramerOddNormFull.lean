import SelmerRank.HigherKramerOddNormUpper
/-! At odd places the quadratic norm quotient is bounded
by the number of rational two-torsion points. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerOddNormFullChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_norm_full (hv : (2:LocalResidue v) ≠ 0)
    (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val) (W : WeierstrassCurve F)
    (hd : W.Δ ≠ 0) (P Q : W.toAffine.Point)
    (hp : P ∉ (ellipticNorm (L:=QuadraticField d h) W).range)
    (hq : Q ∉ (ellipticNorm (L:=QuadraticField d h) W).range)
    (hr : P+Q ∉ (ellipticNorm (L:=QuadraticField d h) W).range) :
    quadraticNormDimension d h W = 2 := by
  let V := (ellipticNorm (L:=QuadraticField d h) W).range
  let i := QuotientAddGroup.mk' V
  have h₁ : i P ≠ 0 := fun he => hp ((QuotientAddGroup.eq_zero_iff _).mp he)
  have h₂ : i Q ≠ 0 := fun he => hq ((QuotientAddGroup.eq_zero_iff _).mp he)
  have h₃ : i P + i Q ≠ 0 := by rw [←map_add]; exact fun he => hr ((QuotientAddGroup.eq_zero_iff _).mp he)
  have he : i P ≠ i Q := by
    intro e
    apply h₃
    rw [e,←two_nsmul]
    exact quadraticNormQuotient_two_kills d h W _
  let f : Fin 4 → quadraticNormQuotient d h W := ![0,i P,i Q,i P+i Q]
  have hi : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢
    all_goals first | exact (h₁ hxy).elim | exact (h₁ hxy.symm).elim | exact (h₂ hxy).elim |
      exact (h₂ hxy.symm).elim | exact (h₃ hxy).elim | exact (h₃ hxy.symm).elim |
      exact (he hxy).elim | exact (he hxy.symm).elim
  have hc := kramer_finite_card v d h W hd
  let : Finite (quadraticNormQuotient d h W) := Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero _ (by decide)))
  have hl := Nat.card_le_card_of_injective f hi
  rw [Nat.card_fin] at hl
  have hu := (kramer_odd_norm_upper v hv d h W hd).trans (twoTorsion_card_le W)
  exact quadratic_dimension_of_card d h W 2 (le_antisymm hu hl)

end SelmerRank.HigherRecord


