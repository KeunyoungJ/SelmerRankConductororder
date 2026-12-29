import SelmerRank.HigherKramerUnramifiedNorm
import SelmerRank.QuarticLowDiscSolubility
import SelmerRank.HigherKramerCard

/-! A non-double norm generates an order two doubling quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v

theorem kramer_norm_generator (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val) (W : WeierstrassCurve F) [W.IsElliptic]
    (hc : Nat.card {P : W.toAffine.Point // 2 • P = 0} = 2)
    (P : (W⁄(QuadraticField d h)).toAffine.Point)
    (hp : ∀ B, 2 • B ≠ ellipticNorm W P) :
    quadraticNormDimension d h W = 0 := by
  let Q := DivisionQuotient W.toAffine.Point 2
  obtain ⟨hf,hc'⟩ := mattuck_division_card v (mattuck_direct K) W 2 (by decide)
  let : Finite Q := hf
  rw [Nat.cast_ofNat,local_order_two_eq_zero v hv,pow_zero,mul_one,hc] at hc'
  let f : Fin 2 → Q := ![0,QuotientAddGroup.mk (ellipticNorm W P)]
  have hi : Function.Injective f := by
    have hp' : (QuotientAddGroup.mk (ellipticNorm W P) : Q) ≠ 0 := by
      intro he
      obtain ⟨X,hX⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
      exact hp X hX
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢
    · exact (hp' hxy.symm).elim
    · exact (hp' hxy).elim
  have hs := (Nat.bijective_iff_injective_and_card f).mpr ⟨hi,by rw [Nat.card_fin,hc']⟩
  apply kramer_norm_zero v d h W
  intro X
  obtain ⟨i,hi'⟩ := hs.2 (QuotientAddGroup.mk X)
  fin_cases i
  · change (0:Q) = QuotientAddGroup.mk X at hi'
    obtain ⟨Y,hY⟩ := (QuotientAddGroup.eq_zero_iff _).mp hi'.symm
    exact ⟨finiteExtensionPointMap W Y,by rw [ellipticNorm_of_base,quadraticField_finrank]; exact hY⟩
  · change (QuotientAddGroup.mk (ellipticNorm W P):Q) = QuotientAddGroup.mk X at hi'
    obtain ⟨Y,hY⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hi'
    refine ⟨P - finiteExtensionPointMap W Y,?_⟩
    rw [map_sub,ellipticNorm_of_base,quadraticField_finrank,show 2 • Y = _ from hY,sub_sub_cancel]

end SelmerRank.HigherRecord

