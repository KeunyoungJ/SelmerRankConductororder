import SelmerRank.HigherHilbertExtension
import SelmerRank.LocalSwan

/-! A nonsquare unit stays nonsquare under a ramified quadratic extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddLiftChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_lift (d : Kˣ) (he : ordPrime K v d = 1)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (x : F) (hx : w x = 1) (hn : ∀ z : F, z^2 ≠ x) :
    ∀ y : QuadraticField (finiteUnitsMap v d) h, y^2 ≠ algebraMap F _ x := by
  intro y hy
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
  have hs : (σ y)^2 = y^2 := by rw [←map_pow,hy,σ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp|hp
  · obtain ⟨z,hz⟩ := hilbert_fixed_field a h σ hσ y hp
    exact hn z (i.injective (by rw [map_pow,hz,hy]))
  let r := quadraticRoot a h
  have hr : r ≠ 0 := quadraticRoot_ne_zero a h
  have hq : σ (y/r) = y/r := by
    rw [map_div₀,hp,show σ r = -r from quadraticRoot_aut_neg a h σ hσ,neg_div_neg_eq]
  obtain ⟨z,hz⟩ := hilbert_fixed_field a h σ hσ _ hq
  have he' : x = z^2*a.val := i.injective (by
    rw [map_mul,map_pow,hz,←quadraticRoot_sq a h,←mul_pow,div_mul_cancel₀ _ hr,hy])
  have hu : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  have hz' : z ≠ 0 := by
    intro e
    rw [he',e,zero_pow (by decide),zero_mul,map_zero] at hx
    contradiction
  rw [he',map_mul,map_pow,hu,←WithZero.exp_log ((w).ne_zero_iff.mpr hz'),
    ←WithZero.exp_nsmul,←WithZero.exp_add,←WithZero.exp_zero,WithZero.exp_injective.eq_iff,nsmul_eq_mul] at hx
  omega

end SelmerRank.HigherRecord

