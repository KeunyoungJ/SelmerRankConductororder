import SelmerRank.HigherKramerCard
import SelmerRank.QuarticLowDiscSolubility
import SelmerRank.TwoTorsionCoordinates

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
local instance kramerOddNormUpperChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_norm_upper (h₂ : (2:LocalResidue v) ≠ 0)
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
  have h₀ : localNatOrder v 2 = 0 := by
    have ht : localValuation v ((2:LocalIntegers v):F) = 1 :=
      (localResidue_nonzero_iff_valuation_one v 2).mp (by rw [map_ofNat]; exact h₂)
    simp [localNatOrder,ht]
  rw [Nat.cast_ofNat,h₀,pow_zero,mul_one] at hc
  exact (Nat.card_le_card_of_surjective f hs).trans_eq hc

end SelmerRank.HigherRecord

