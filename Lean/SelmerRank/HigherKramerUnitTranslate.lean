import SelmerRank.HigherKramerFiniteDifference

/-! Any unit can be subtracted from a square to obtain a nonsquare unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local notation "A" => LocalIntegers v
local notation "φ" => IsLocalRing.residue A

theorem kramer_unit_translate (hv : (6:𝓞 K) ∉ v.asIdeal) (b : F) (hb : w b = 1) :
    ∃ x : F, w (x^2-b) = 1 ∧ ∀ y : F, y^2 ≠ x^2-b := by
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  let c : A := ⟨b,hb.le⟩
  have hc := (localResidue_nonzero_iff_valuation_one v c).mpr hb
  obtain ⟨z,hz⟩ := kramer_finite_difference (tameResidue_two_ne_zero v hv) (-φ c) (neg_ne_zero.mpr hc)
  obtain ⟨u,hu⟩ := IsLocalRing.residue_surjective (R:=A) z
  have h₂ : ¬ IsSquare (φ (u^2-c)) := by rw [map_sub,map_pow,hu,sub_eq_add_neg]; exact hz
  have h₃ := (localResidue_nonzero_iff_valuation_one v (u^2-c)).mp
    (fun e => h₂ ⟨0,by rw [e,mul_zero]⟩)
  rw [←ValuationSubring.coe_subtype,map_sub,map_pow] at h₃
  change w ((u:F)^2-b) = 1 at h₃
  refine ⟨u,h₃,?_⟩
  intro y hy
  have hy' : w y ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le
    rw [←map_pow,hy,h₃,one_pow]
  let Y : A := ⟨y,hy'⟩
  apply h₂
  refine ⟨φ Y,?_⟩
  rw [←map_mul,←pow_two]
  exact congrArg φ (Subtype.ext hy.symm)

end SelmerRank.HigherRecord


