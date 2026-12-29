import SelmerRank.HigherKramerLocal
import SelmerRank.HigherMattuckDirect

/-! Finiteness of the quadratic norm quotient for any nonsingular
Weierstrass model over a finite completion. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerCardChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_finite_card (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val) (W : WeierstrassCurve F)
    (hd : W.Δ ≠ 0) :
    Nat.card (quadraticNormQuotient d h W) = 2 ^ quadraticNormDimension d h W := by
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  let : Finite (DivisionQuotient W.toAffine.Point 2) := (mattuck_division_card v (mattuck_direct K) W 2 (by decide)).1
  let U := (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range
  let V := (ellipticNorm (L:=QuadraticField d h) W).range
  have hle : U ≤ V := by
    rintro x ⟨P,rfl⟩
    refine ⟨finiteExtensionPointMap W P,?_⟩
    rw [ellipticNorm_of_base,quadraticField_finrank]
    rfl
  let f := QuotientAddGroup.map U V (AddMonoidHom.id _) (fun _ hx => hle hx)
  let : Finite (quadraticNormQuotient d h W) := Finite.of_surjective f (by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ P => exact ⟨QuotientAddGroup.mk P,rfl⟩)
  exact prime_module_card 2 (quadraticNormQuotient_two_kills d h W)

end SelmerRank.HigherRecord

