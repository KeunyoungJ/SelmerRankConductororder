import SelmerRank.HigherKramerGeneralNorm
import SelmerRank.HigherKramerUnramifiedNorm
import SelmerRank.HigherKramerChange

/-! A good integral model at an odd prime can be used directly, after completing the square. -/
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
local instance kramerGeneralGoodChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_general_good (h₂ : (2:k) ≠ 0) (d : Fˣ)
    (h : ∀ z : F, z^2 ≠ d.val) (hd : w d.val = 1)
    (W : WeierstrassCurve F) (hW : W.HasGoodReduction A) :
    quadraticNormDimension d h W = 0 := by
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
  let a : A := ⟨d.val,hd.le⟩
  have hn : ¬IsSquare (φ a) := fun hs => by
    obtain ⟨z,hz⟩ := kramer_odd_residue_lift v h₂ a ((localResidue_nonzero_iff_valuation_one v _).mpr hd) hs
    exact h z hz
  obtain ⟨B,hB⟩ := exists_valuationSubring_extension (L:=QuadraticField d h) A
  have hs := kramer_general_norm_surjective v d h B hB (C • V) he he' h₂ a rfl hn
  rw [←map_variableChange,show V.map (A).subtype = W from baseChange_integralModel_eq A W] at hs
  exact kramer_norm_zero v d h W (kramer_norm_surjective_change W (C.map (A).subtype) hs)

end SelmerRank.HigherRecord

