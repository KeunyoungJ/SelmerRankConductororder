import SelmerRank.HigherKramerTorsion
import SelmerRank.HigherKramerCard
import SelmerRank.QuarticLowDiscSolubility

/-! At odd residue characteristic a short curve and its quadratic twist
have equal indices of doubling. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem kramer_twist_roots {F : Type} [Field F] (x y : F) (d : Fˣ) :
    Nat.card (Option {z : F // z^3+x*z+y = 0}) =
      Nat.card (Option {z : F // z^3+(d.val^2*x)*z+d.val^3*y = 0}) := by
  let f : {z : F // z^3+x*z+y = 0} → {z : F // z^3+(d.val^2*x)*z+d.val^3*y = 0} :=
    fun z => ⟨d.val*z.val,by linear_combination d.val^3*z.property⟩
  have hi : Function.Injective f := by
    intro z r h
    exact Subtype.ext (mul_left_cancel₀ d.ne_zero (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    intro z
    have he : (z.val/d.val)^3+x*(z.val/d.val)+y = 0 := by
      field_simp
      linear_combination z.property
    exact ⟨⟨z.val/d.val,he⟩,Subtype.ext (mul_div_cancel₀ _ d.ne_zero)⟩
  exact Nat.card_congr (Equiv.optionCongr (Equiv.ofBijective f ⟨hi,hs⟩))

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerTwistCardChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_twist_division_card (hv : (6:𝓞 K) ∉ v.asIdeal) (x y : F) (d : Fˣ)
    (hd : (localShort x y).Δ ≠ 0) (ht : (localShortTwist x y d).Δ ≠ 0) :
    Nat.card (DivisionQuotient (localShort x y).toAffine.Point 2) =
      Nat.card (DivisionQuotient (localShortTwist x y d).toAffine.Point 2) := by
  let : (localShort x y).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hd)
  let : (localShortTwist x y d).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr ht)
  rw [(mattuck_division_card v (mattuck_direct K) _ _ (by decide)).2,
    (mattuck_division_card v (mattuck_direct K) _ _ (by decide)).2,Nat.cast_ofNat,local_order_two_eq_zero v hv,pow_zero,
    mul_one,mul_one]
  simp only [two_nsmul]
  rw [show localShort x y = ⟨0,0,0,x,y⟩ from rfl,
    show localShortTwist x y d = ⟨0,0,0,d.val^2*x,d.val^3*y⟩ from rfl,
    kramer_residue_card x y (by norm_num) hd,
    kramer_residue_card _ _ (by norm_num) ht]
  exact kramer_twist_roots x y d

end SelmerRank.HigherRecord

