import SelmerRank.HigherKramerNonrootDominance
import SelmerRank.HigherKramerNearUnit
import SelmerRank.HigherHilbertBilinear

/-! For a cubic with dominant constant term the discriminant
correction has square class three. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerConstantBitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_constant_bit (p : LocalIntegers v × LocalIntegers v)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hd : (localEquation v p).Δ ≠ 0)
    (h : w (p.1:F)^3 < w (p.2:F)^2) (a : Kˣ) :
    normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p) =
      normBit (finiteUnitsMap v a) (Units.mk0 3 (by norm_num)) := by
  let x := (p.1:F)
  let y := (p.2:F)
  have hy : y ≠ 0 := fun e => h.not_ge (by rw [show (p.2:F) = 0 from e,map_zero,zero_pow (by decide)]; exact zero_le)
  have hs : w (4*x^3/(27*y^2)) < 1 := by
    rw [map_div₀,map_mul,map_mul,map_pow,map_pow,(localTame_constants v hv).2.1,
      (localTame_constants v hv).2.2,one_mul,one_mul,div_lt_iff₀ (pow_pos ((w).pos_iff.mpr hy) _),one_mul]
    exact h
  obtain ⟨_,s,hn,hs'⟩ := kramer_near_unit v hv 1 _ (map_one _) hs
  let t := Units.mk0 (12*y*s) (mul_ne_zero (mul_ne_zero (by norm_num) hy) hn)
  have hz : -1 * localDiscUnit v p = Units.mk0 3 (by norm_num)*t^2 := by
    rw [localDiscUnit,dite_eq_left hd]
    apply Units.ext
    rw [Units.val_mul,Units.val_neg,Units.val_one,Units.val_mk0,neg_mul,one_mul,
      Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mk0,localEquation_disc,localDiscriminant]
    change -(-(16:F)*(4*x^3+27*y^2)) = 3*(12*y*s)^2
    rw [mul_pow,←one_mul (s^2),←hs']
    field_simp
    ring
  rw [hz,normBit_mul_square_right _ (hilbert_finite_index_dvd v a)]

end SelmerRank.HigherRecord

