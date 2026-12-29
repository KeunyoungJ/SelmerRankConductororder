import SelmerRank.HigherKramerCard
import SelmerRank.QuarticLowDiscSolubility
import SelmerRank.TwoTorsionCoordinates

/-! At odd tame places the quadratic norm quotient is bounded
by the number of rational two-torsion points. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerNormUpperChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_norm_upper (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val) (W : WeierstrassCurve F)
    (hd : W.Δ ≠ 0) :
    Nat.card (quadraticNormQuotient d h W) ≤ Nat.card {P : W.toAffine.Point // 2 • P=0} := by
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨hf,hc⟩ := mattuck_division_card v (mattuck_direct K) W 2 (by decide)
  let : Finite (DivisionQuotient W.toAffine.Point 2) := hf
  let U := (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range
  let V := (ellipticNorm (L:=QuadraticField d h) W).range
  have hle : U ≤ V := by
    rintro x ⟨P,rfl⟩
    refine ⟨finiteExtensionPointMap W P,?_⟩
    rw [ellipticNorm_of_base,quadraticField_finrank]
    rfl
  let f := QuotientAddGroup.map U V (AddMonoidHom.id _) (fun _ hx => hle hx)
  have hs : Function.Surjective f := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ P => exact ⟨QuotientAddGroup.mk P,rfl⟩
  rw [Nat.cast_ofNat,local_order_two_eq_zero v hv,pow_zero,mul_one] at hc
  exact (Nat.card_le_card_of_surjective f hs).trans_eq hc

theorem kramer_norm_full (hv : (6:𝓞 K) ∉ v.asIdeal)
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
  have hu := (kramer_norm_upper v hv d h W hd).trans (twoTorsion_card_le W)
  exact quadratic_dimension_of_card d h W 2 (le_antisymm hu hl)

end SelmerRank.HigherRecord

