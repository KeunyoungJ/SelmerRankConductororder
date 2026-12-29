import SelmerRank.HigherKramerGeneralGood
import SelmerRank.HigherKramerQuotient
import SelmerRank.HigherKramerCard

/-! Coordinate changes preserve the parity of the discriminant order. -/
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
local instance kramerGoodDimensionChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_change_parity (W : WeierstrassCurve F) (hd : W.Δ ≠ 0)
    (C : VariableChange F) :
    (completionOrder v (C • W).Δ : ZMod 2) = (completionOrder v W.Δ : ZMod 2) := by
  rw [completionOrder,variableChange_Δ,map_mul,map_pow,WithZero.log_mul
    ((pow_ne_zero 12 ((w).ne_zero_iff.mpr (Units.ne_zero _)))) ((w).ne_zero_iff.mpr hd),
    WithZero.log_pow,nsmul_eq_mul]
  simp [completionOrder,show (12:ZMod 2) = 0 by decide]

theorem kramer_good_dimension (hC : LocalConductorInput K)
    (h₂ : (2:LocalResidue v) ≠ 0) (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
    (hd : w d.val = 1) (W : WeierstrassCurve F) (hW : W.Δ ≠ 0)
    (hf : localConductorExponent v hC W = 0) :
    (quadraticNormDimension d h W : ZMod 2) =
      (localConductorExponent v hC W : ZMod 2) + (completionOrder v W.Δ : ZMod 2) := by
  obtain ⟨C,hc⟩ := W.exists_isMinimal A
  have he := (local_good_iff_zero v hC W hW C hc).mp hf
  have hg : (C • W).HasGoodReduction A := by
    rw [hasGoodReduction_iff]
    exact ⟨hc,(localValuation_eq_one_iff v _).mp he⟩
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hW⟩
  have h₂' := kramer_general_good v h₂ d h hd (C • W) hg
  have hq : quadraticNormDimension d h W = 0 := by
    exact quadratic_dimension_of_card d h W 0 (by
      rw [←kramer_norm_card_change d h W C,kramer_finite_card v d h _ (C • W).Δ'.ne_zero,h₂'])
  rw [hq,hf,←kramer_change_parity v W hW C,completionOrder,he]
  simp

end SelmerRank.HigherRecord

