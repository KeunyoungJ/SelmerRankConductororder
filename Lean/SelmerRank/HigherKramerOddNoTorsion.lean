import SelmerRank.HigherKramerOddRootTwist
import SelmerRank.HigherKramerNoTorsion

/-! At an odd place, absence of rational two-torsion implies
surjectivity of the norm for any quadratic extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerOddNoTorsionChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_nonroot_norm (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
    (x y : F) (hd : (localShort x y).Δ ≠ 0) (hn : ∀ t : F, t^3+x*t+y ≠ 0)
    (h₂ : (2:LocalResidue v) ≠ 0) :
    quadraticNormDimension d h (localShort x y) = 0 := by
  let W := localShort x y
  let : W.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hd)
  let S := {t : F // t^3+x*t+y = 0}
  let : IsEmpty S := ⟨fun t => hn _ t.property⟩
  let : Unique (Option S) := ⟨⟨none⟩,fun t => by cases t with
    | none => rfl
    | some z => exact isEmptyElim z⟩
  have h₀ : localNatOrder v 2 = 0 := by
    have ht : w ((2:A):F) = 1 := (localResidue_nonzero_iff_valuation_one v 2).mp (by rw [map_ofNat]; exact h₂)
    simp [localNatOrder,ht]
  have hc : Nat.card (DivisionQuotient W.toAffine.Point 2) = 1 := by
    rw [(mattuck_division_card v (mattuck_direct K) _ _ (by decide)).2,Nat.cast_ofNat,
      h₀,pow_zero,mul_one]
    simp only [two_nsmul]
    rw [show W = ⟨0,0,0,x,y⟩ from rfl,kramer_residue_card x y (by norm_num) hd]
    exact Nat.card_unique
  let : Subsingleton (DivisionQuotient W.toAffine.Point 2) := (Nat.card_eq_one_iff_unique.mp hc).1
  have h₁ (P : W.toAffine.Point) : ∃ Q, 2 • Q = P := by
    have he : (QuotientAddGroup.mk P : DivisionQuotient W.toAffine.Point 2) = 0 :=
      Subsingleton.elim _ _
    exact (QuotientAddGroup.eq_zero_iff P).mp he
  apply kramer_norm_zero v d h W
  intro P
  obtain ⟨Q,hQ⟩ := h₁ P
  exact ⟨finiteExtensionPointMap W Q,by rw [ellipticNorm_of_base,quadraticField_finrank,hQ]⟩

end SelmerRank.HigherRecord

