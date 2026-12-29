import SelmerRank.HigherKramerTwistDimension
import SelmerRank.QuarticLowDiscSolubility

/-! The norm image equals the doubling subgroup if a generator
of the order two doubling quotient has divisible norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v

theorem kramer_odd_double_generator (hv : (2:LocalResidue v) ≠ 0)
    (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (P : (W⁄(QuadraticField d h)).toAffine.Point)
    (hp : ∀ X, 2 • X ≠ P) (hn : ∃ B, ellipticNorm W P = 2 • B)
    (hc : Nat.card (DivisionQuotient (W⁄(QuadraticField d h)).toAffine.Point 2) = 2)
    (hc' : Nat.card {X : W.toAffine.Point // 2 • X = 0} = 2) :
    quadraticNormDimension d h W = 1 := by
  let C := (W⁄(QuadraticField d h)).toAffine.Point
  let Q := DivisionQuotient C 2
  let : Finite Q := Nat.finite_of_card_ne_zero (hc.trans_ne (by decide))
  let f : Fin 2 → Q := ![0,QuotientAddGroup.mk P]
  have hi : Function.Injective f := by
    have hp' : (QuotientAddGroup.mk P : Q) ≠ 0 := by
      intro he
      obtain ⟨X,hX⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
      exact hp X hX
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢
    · exact (hp' hxy.symm).elim
    · exact (hp' hxy).elim
  have hs := (Nat.bijective_iff_injective_and_card f).mpr ⟨hi,by rw [Nat.card_fin,hc]⟩
  have hN (X : C) : ∃ B, ellipticNorm W X = 2 • B := by
    obtain ⟨i,hi'⟩ := hs.2 (QuotientAddGroup.mk X)
    fin_cases i
    · change (0:Q) = QuotientAddGroup.mk X at hi'
      obtain ⟨Y,hY⟩ := (QuotientAddGroup.eq_zero_iff _).mp hi'.symm
      exact ⟨ellipticNorm W Y,by rw [←map_nsmul]; exact congrArg (ellipticNorm W) hY.symm⟩
    · change (QuotientAddGroup.mk P:Q) = QuotientAddGroup.mk X at hi'
      obtain ⟨Y,hY⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hi'
      obtain ⟨B,hB⟩ := hn
      refine ⟨B - ellipticNorm W Y,?_⟩
      rw [smul_sub,←hB,←map_nsmul,←map_sub]
      exact congrArg (ellipticNorm W) (show X = P-2 • Y by rw [show 2 • Y = P-X from hY,sub_sub_cancel])
  obtain ⟨_,he⟩ := mattuck_division_card v (mattuck_direct K) W 2 (by decide)
  have ht : localNatOrder v 2 = 0 := by
    have h' : localValuation v ((2:LocalIntegers v):F) = 1 :=
      (localResidue_nonzero_iff_valuation_one v 2).mp (by rw [map_ofNat]; exact hv)
    simp [localNatOrder,h']
  rw [Nat.cast_ofNat,ht,pow_zero,mul_one,hc'] at he
  exact quadratic_dimension_of_card d h W 1 ((kramer_double_card v d h W hN).trans he)

end SelmerRank.HigherRecord


