import SelmerRank.HigherKramerOddUnit
import SelmerRank.HigherKramerOddBit

/-! Detect the base square class by its image in the ramified
quadratic extension and the parity of its valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerBaseSquareChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_base_square (d : Kˣ) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val) (x : F) :
    (∃ z : QuadraticField (finiteUnitsMap v d) h, z^2 = algebraMap F _ x) ↔
    (∃ z : F, z^2 = x) ∨ (∃ z : F, x = (finiteUnitsMap v d).val*z^2) := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let r := quadraticRoot a h
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
    have hs : (σ z)^2 = z^2 := by rw [←map_pow,hz,σ.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp|hp
    · obtain ⟨b,hb⟩ := hilbert_fixed_field a h σ hσ z hp
      exact Or.inl ⟨b,i.injective (by rw [map_pow,hb,hz])⟩
    have hq : σ (z/r) = z/r := by
      rw [map_div₀,hp,show σ r = -r from quadraticRoot_aut_neg a h σ hσ,neg_div_neg_eq]
    obtain ⟨b,hb⟩ := hilbert_fixed_field a h σ hσ _ hq
    exact Or.inr ⟨b,i.injective (by
      rw [map_mul,map_pow,hb,←quadraticRoot_sq a h,←mul_pow,mul_div_cancel₀ _ (quadraticRoot_ne_zero a h),hz])⟩
  · rintro (⟨z,hz⟩|⟨z,hz⟩)
    · exact ⟨i z,by rw [←map_pow,hz]⟩
    · exact ⟨r*i z,by rw [mul_pow,show r^2 = i a.val from quadraticRoot_sq a h,←map_pow,←map_mul,←hz]⟩

theorem kramer_parameter_odd (d : Kˣ) (he : ordPrime K v d = 1) (x : F) (hx : x ≠ 0) :
    ¬ (2:ℤ) ∣ completionOrder v ((finiteUnitsMap v d).val*x^2) := by
  have ha : w (finiteUnitsMap v d).val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  rw [completionOrder,map_mul,map_pow,WithZero.log_mul ((w).ne_zero_iff.mpr (finiteUnitsMap v d).ne_zero)
    (pow_ne_zero _ ((w).ne_zero_iff.mpr hx)),ha,WithZero.log_exp,WithZero.log_pow,nsmul_eq_mul]
  omega

theorem kramer_base_even (d : Kˣ) (he : ordPrime K v d = 1)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val) (x : F) (hx : x ≠ 0)
    (ho : (2:ℤ) ∣ completionOrder v x) :
    (∃ z : QuadraticField (finiteUnitsMap v d) h, z^2 = algebraMap F _ x) ↔ ∃ z : F, z^2 = x := by
  rw [kramer_base_square v d h x]
  refine or_iff_left_of_imp ?_
  rintro ⟨z,hz⟩
  have hu : z ≠ 0 := fun e => hx (by rw [hz,e,zero_pow (by decide),mul_zero])
  exact (kramer_parameter_odd v d he z hu (hz ▸ ho)).elim

end SelmerRank.HigherRecord

