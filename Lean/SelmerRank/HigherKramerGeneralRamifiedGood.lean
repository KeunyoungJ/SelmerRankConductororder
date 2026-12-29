import SelmerRank.HigherKramerGeneralRamifiedParity
import SelmerRank.HigherKramerQuotient
import SelmerRank.HigherKramerUnramifiedNorm
import SelmerRank.HigherKramerChange

/-! At an odd prime, completing the square over the local integers gives the ramified norm formula for a good equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local notation "w" => localValuation v
local instance kramerGeneralRamifiedGoodChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_general_ramified_good (h₂ : (2:k) ≠ 0) (d : Kˣ)
    (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (W : WeierstrassCurve F) (hd : W.Δ ≠ 0) (hW : W.HasGoodReduction A) :
    (quadraticNormDimension (finiteUnitsMap v d) (odd_order_local_nonsquare v d hodd) W : ZMod 2) =
      normBit (finiteUnitsMap v d) (Units.mk0 W.Δ hd) := by
  let := hW.toIsMinimal
  let V := W.integralModel A
  have hV : V.Δ ≠ 0 := by
    intro he
    have h₀ := (localValuation_eq_one_iff v _).mpr hW.goodReduction
    rw [←integralModel_Δ_eq A W,show (W.integralModel A).Δ = 0 from he,map_zero,map_zero] at h₀
    exact zero_ne_one h₀
  have hv : IsUnit V.Δ := by
    rw [←IsLocalRing.notMem_maximalIdeal,←IsLocalRing.residue_eq_zero_iff]
    apply (localResidue_nonzero_iff_valuation_one v _).mpr
    change w (algebraMap A F (W.integralModel A).Δ) = 1
    rw [integralModel_Δ_eq A W]
    exact (localValuation_eq_one_iff v _).mpr hW.goodReduction
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (fun e => hV (by rw [←integralModel_Δ_eq A W] at e; exact (IsFractionRing.injective A F) (e.trans (map_zero _).symm)))⟩
  let : V.IsElliptic := ⟨hv⟩
  have hu : IsUnit (2:A) := IsLocalRing.notMem_maximalIdeal.mp
    (by rw [←IsLocalRing.residue_eq_zero_iff,map_ofNat]; exact h₂)
  obtain ⟨u,hu⟩ := hu
  let q := (u⁻¹).val
  have hq : 2*q = 1 := by rw [←hu]; exact u.mul_inv
  let C : VariableChange A := ⟨1,0,-q*V.a₁,-q*V.a₃⟩
  have he : (C • V).a₁ = 0 := by
    simp [C,variableChange_a₁]
    linear_combination -V.a₁*hq
  have he' : (C • V).a₃ = 0 := by
    simp [C,variableChange_a₃]
    linear_combination -V.a₃*hq
  let D := C.map (A).subtype
  have hh := kramer_general_ramified_parity v d hodd (C • V) he he' h₂
  have hmodel : (C • V).map (A).subtype = D • W := by
    rw [←map_variableChange,show V.map (A).subtype = W from baseChange_integralModel_eq A W]
    rfl
  let a := finiteUnitsMap v d
  let h := odd_order_local_nonsquare v d hodd
  have hcard : quadraticNormDimension a h ((C • V).map (A).subtype) =
      quadraticNormDimension a h W := by
    rw [hmodel]
    apply quadratic_dimension_of_card
    rw [kramer_norm_card_change _ _ W D,kramer_finite_card v a h W hd]
  have hΔ : ((C • V).map (A).subtype).Δ = W.Δ := by
    rw [hmodel,variableChange_Δ,show D.u = 1 by simp [D,C,VariableChange.map],inv_one,Units.val_one,one_pow,one_mul]
  rw [hcard] at hh
  rw [←hh]
  congr 1
  exact Units.ext hΔ

end SelmerRank.HigherRecord
