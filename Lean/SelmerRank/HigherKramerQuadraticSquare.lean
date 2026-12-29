import SelmerRank.HigherHilbertExtension
import SelmerRank.HigherKramerCard

/-! A square in the local unramified quadratic field coming
from the base field has even valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerSquareChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_quadratic_square (d : Kˣ) (he : ordPrime K v d = 0)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (x : F) (y : QuadraticField (finiteUnitsMap v d) h)
    (hy : y^2 = algebraMap F _ x) :
    (2:ℤ) ∣ completionOrder v x := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
  have hs : (σ y)^2 = y^2 := by rw [←map_pow,hy,σ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp|hp
  · obtain ⟨z,hz⟩ := hilbert_fixed_field a h σ hσ y hp
    have hx : x = z^2 := i.injective (by rw [map_pow,hz,hy])
    rw [hx,completionOrder,map_pow,WithZero.log_pow,nsmul_eq_mul]
    omega
  let r := quadraticRoot a h
  have hr : r ≠ 0 := quadraticRoot_ne_zero a h
  have hq : σ (y/r) = y/r := by
    rw [map_div₀,hp,show σ r = -r from quadraticRoot_aut_neg a h σ hσ,neg_div_neg_eq]
  obtain ⟨z,hz⟩ := hilbert_fixed_field a h σ hσ (y/r) hq
  have hx : x = z^2*a.val := i.injective (by
    rw [map_mul,map_pow,hz,←quadraticRoot_sq a h,←mul_pow,div_mul_cancel₀ _ hr,hy])
  have ha : localValuation v a.val = 1 := by
    change localValuation v (algebraMap K F d.val) = 1
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
  rw [hx,completionOrder,map_mul,ha,mul_one,map_pow,WithZero.log_pow,nsmul_eq_mul]
  omega

end SelmerRank.HigherRecord

