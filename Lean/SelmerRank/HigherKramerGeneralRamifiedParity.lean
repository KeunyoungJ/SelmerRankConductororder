import SelmerRank.HigherKramerGeneralRamifiedCard
import SelmerRank.HigherKramerGeneralTorsion
import SelmerRank.HigherKramerOddDisc

/-! The ramified norm index of a good equation over an odd local field is determined modulo two by its discriminant. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local instance kramerGeneralRamifiedParityChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

local notation "F" => LocalField v
local notation "w" => localValuation v
local notation "φ" => IsLocalRing.residue A
local notation "k" => LocalResidue v

theorem kramer_general_ramified_parity (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (U : WeierstrassCurve A) [U.IsElliptic] (h₁ : U.a₁=0) (h₃ : U.a₃=0) (h₂ : (2:k) ≠ 0) :
    (quadraticNormDimension (finiteUnitsMap v d) (odd_order_local_nonsquare v d hodd)
      (U.map (A).subtype) : ZMod 2) =
      normBit (finiteUnitsMap v d) (Units.mk0 _ (U.map (A).subtype).Δ'.ne_zero) := by
  let : Fintype k := Fintype.ofFinite _
  let W := U.map (A).subtype
  let V := U.map φ
  let a := Units.mk0 _ W.Δ'.ne_zero
  have hd : a.val = (U.Δ:F) := by
    change W.Δ = _
    rw [show W = U.map (A).subtype from rfl,map_Δ]
    rfl
  have ha : w a.val = 1 := by
    rw [hd]
    exact (localResidue_nonzero_iff_valuation_one v U.Δ).mp
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr U.Δ'.isUnit)
  have hn : V.Δ ≠ 0 := V.Δ'.ne_zero
  have hres : φ ⟨a.val,ha.le⟩ = V.Δ := by
    rw [show V = U.map φ from rfl,map_Δ]
    exact congrArg φ (Subtype.ext hd)
  have hmem : a ∈ quadraticNorms (finiteUnitsMap v d) ↔ IsSquare V.Δ := by
    rw [←hres]
    exact ⟨hilbert_odd_unit v d hodd _ ha,fun hs => kramer_odd_unit_square v h₂ _ ha hs _⟩
  have hcard := kramer_finite_card v _ (odd_order_local_nonsquare v d hodd) W W.Δ'.ne_zero
  have hq := kramer_general_ramified_card v d hodd U h₁ h₃ h₂
  change (quadraticNormDimension (finiteUnitsMap v d) (odd_order_local_nonsquare v d hodd) W : ZMod 2) = normBit _ a
  rw [←Nat.log_pow (b:=2) (by decide : 1 < 2) (quadraticNormDimension (finiteUnitsMap v d)
      (odd_order_local_nonsquare v d hodd) W),←hcard,hq]
  have he : V = ⟨0,V.a₂,0,V.a₄,V.a₆⟩ := by ext1 <;> simp [V,h₁,h₃]
  rw [normBit,hmem,he,kramer_general_residue_parity _ _ _ h₂ (he ▸ hn)]

end SelmerRank.HigherRecord
