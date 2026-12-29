import SelmerRank.HigherKramerEvenLower
import SelmerRank.HigherKramerSampleNorm
import SelmerRank.HigherKramerNormUpper
import SelmerRank.HigherKramerEvenResidual

/-! The norm dimension is one for the remaining multiplicative models
with even pair order. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerEvenDimensionChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_non_double_norm (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
    (W : WeierstrassCurve F) [W.IsElliptic] (P : (W⁄(QuadraticField d h)).toAffine.Point)
    (hp : ∀ Q, 2 • Q ≠ ellipticNorm W P) :
    quadraticNormDimension d h W < 2 := by
  let U := (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range
  let N := ellipticNorm (L:=QuadraticField d h) W
  have hle : U ≤ N.range := by
    rintro _ ⟨Q,rfl⟩
    exact ⟨finiteExtensionPointMap W Q,by rw [ellipticNorm_of_base,quadraticField_finrank]; rfl⟩
  have hne : U.relIndex N.range ≠ 1 := by
    intro he
    obtain ⟨Q,hQ⟩ := AddSubgroup.relIndex_eq_one.mp he (show N P ∈ N.range from ⟨P,rfl⟩)
    exact hp Q hQ
  obtain ⟨_,hc⟩ := mattuck_division_card v (mattuck_direct K) W 2 (by decide)
  rw [Nat.cast_ofNat,local_order_two_eq_zero v hv,pow_zero,mul_one] at hc
  have h₁ : U.relIndex N.range * 2 ^ quadraticNormDimension d h W ≤ 4 := by
    rw [←kramer_finite_card v d h W W.Δ'.ne_zero,←AddSubgroup.index_eq_card,
      AddSubgroup.relIndex_mul_index hle,AddSubgroup.index_eq_card]
    exact hc.trans_le (twoTorsion_card_le W)
  have h₂ : U.relIndex N.range ≠ 0 := by
    intro e
    have h₃ := AddSubgroup.relIndex_mul_index hle
    rw [e,zero_mul,AddSubgroup.index_eq_card] at h₃
    exact Nat.card_pos.ne' h₃.symm
  by_contra! hz
  have hp' : 4 ≤ 2 ^ quadraticNormDimension d h W := by
    exact (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hz)
  have h₃ : 2 ≤ U.relIndex N.range := by omega
  exact (show ¬ (2:ℕ)*4 ≤ 4 by decide) ((Nat.mul_le_mul h₃ hp').trans h₁)

theorem kramer_even_dimension (K : Type) [Field K] [NumberField K] : TameEvenResidual K := by
  intro v a
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hv he W hW hW' r hr hc hd ho
  have hn := kramer_even_lower v hv a he h W r hr hc hd ho
  suffices h₁ : quadraticNormDimension (finiteUnitsMap v a) h W < 2 by omega
  by_cases hs : ∃ t : LocalField v, t^2 = -3*r^2-4*W.a₄
  · obtain ⟨t,ht⟩ := hs
    obtain ⟨P,hP⟩ := kramer_sample_norm v hv a he h W r hr hc hd t ht
    exact kramer_non_double_norm v hv _ h W P hP
  push Not at hs
  have h₂ := (kramer_norm_upper v hv _ h W W.Δ'.ne_zero).trans_eq
    (kramer_unique_root_card W W.Δ'.ne_zero r hr hs)
  rw [kramer_finite_card v _ h W W.Δ'.ne_zero] at h₂
  by_contra! hz
  have hp : 4 ≤ 2 ^ quadraticNormDimension (finiteUnitsMap v a) h W :=
    pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hz
  omega

end SelmerRank.HigherRecord

