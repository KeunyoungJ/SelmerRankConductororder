import SelmerRank.HigherHilbertResidue
import SelmerRank.HigherKramerOddHensel

/-! Unit norm equations at all odd residue characteristics. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)
local notation "w" => localValuation v

theorem kramer_odd_unit_square (h₂ : (2:k) ≠ 0) (a : Fˣ)
    (ha : w a.val = 1) (hs : IsSquare (φ ⟨a.val,ha.le⟩)) :
    ∀ d : Fˣ, a ∈ quadraticNorms d := by
  obtain ⟨x,hx⟩ := kramer_odd_residue_lift v h₂ ⟨a.val,ha.le⟩
    ((localResidue_nonzero_iff_valuation_one v _).mpr ha) hs
  exact fun _ => ⟨x,0,by rw [hx,zero_pow (by decide),mul_zero,sub_zero]⟩

theorem kramer_odd_unit_norm (h₂ : (2:k) ≠ 0) (d a : Fˣ)
    (hd : w d.val = 1) (ha : w a.val = 1) : a ∈ quadraticNorms d := by
  let : Fintype k := Fintype.ofFinite _
  let D : A := ⟨d.val,hd.le⟩
  let U : A := ⟨a.val,ha.le⟩
  have hD : φ D ≠ 0 := (localResidue_nonzero_iff_valuation_one v D).mpr hd
  obtain ⟨x,y,h⟩ := hilbert_residue_norm (φ U) (φ D) hD
  by_cases hx : x = 0
  · have hz : w (a/(-d)).val = 1 := by
      rw [Units.val_div_eq_div_val,Units.val_neg,map_div₀,(w).map_neg,ha,hd,div_one]
    have hs : IsSquare (φ ⟨(a/(-d)).val,hz.le⟩) := by
      refine ⟨y,?_⟩
      have hu : (⟨(a/(-d)).val,hz.le⟩ : A) * (-D) = U := by
        apply Subtype.ext
        change (a/(-d)).val * (-(d:F)) = a.val
        rw [Units.val_div_eq_div_val,Units.val_neg,div_mul_cancel₀ _ (neg_ne_zero.mpr d.ne_zero)]
      apply mul_right_cancel₀ (neg_ne_zero.mpr hD)
      rw [←map_neg,←map_mul,hu,map_neg,←h,hx,zero_pow (by decide),zero_sub]
      ring
    have ht := kramer_odd_unit_square v h₂ _ hz hs d
    have hn : -d ∈ quadraticNorms d := ⟨0,1,by simp⟩
    have hm := (quadraticNorms d).mul_mem ht hn
    rw [div_mul_cancel] at hm
    exact hm
  obtain ⟨Y,hY⟩ := IsLocalRing.residue_surjective (R:=A) y
  have he : φ (U+D*Y^2) = x^2 := by rw [map_add,map_mul,map_pow,hY,←h]; ring
  obtain ⟨X,hX⟩ := kramer_odd_residue_lift v h₂ (U+D*Y^2)
    (he ▸ pow_ne_zero 2 hx) (he.symm ▸ IsSquare.sq x)
  refine ⟨X,Y,?_⟩
  rw [hX,←ValuationSubring.coe_subtype,map_add,map_mul,map_pow]
  exact add_sub_cancel_right _ _

end SelmerRank.HigherRecord


