import SelmerRank.HigherKramerBaseSquare

/-! The square-class test over a ramified extension and
invariance under multiplication by an explicit square. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerBaseProductChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_sq_mul {E : Type} [Field E] (x y : E) (hy : y ≠ 0) :
    (∃ z, z^2 = x*y^2) ↔ ∃ z, z^2 = x := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z/y,by rw [div_pow,hz,mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]⟩
  · rintro ⟨z,hz⟩
    exact ⟨z*y,by rw [mul_pow,hz]⟩

theorem kramer_sq_product (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    (∃ z : QuadraticField (finiteUnitsMap v d) h, z^2 = algebraMap F _ (x*y)) ↔
      ((∃ z : QuadraticField (finiteUnitsMap v d) h, z^2 = algebraMap F _ x) ↔
       (∃ z : QuadraticField (finiteUnitsMap v d) h, z^2 = algebraMap F _ y)) := by
  let i := algebraMap F (QuadraticField (finiteUnitsMap v d) h)
  constructor
  · rintro ⟨z,hz⟩
    rw [map_mul] at hz
    constructor
    · rintro ⟨u,hu⟩
      have hn : u ≠ 0 := fun e => (map_ne_zero i).mpr hx (by rw [←hu,e,zero_pow (by decide)])
      exact ⟨z/u,by rw [div_pow,hz,←hu,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]⟩
    · rintro ⟨u,hu⟩
      have hn : u ≠ 0 := fun e => (map_ne_zero i).mpr hy (by rw [←hu,e,zero_pow (by decide)])
      exact ⟨z/u,by rw [div_pow,hz,←hu,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]⟩
  · intro hs
    by_cases h₁ : ∃ z : QuadraticField (finiteUnitsMap v d) h, z^2 = i x
    · obtain ⟨z,hz⟩ := hs.mp h₁
      obtain ⟨u,hu⟩ := h₁
      exact ⟨u*z,by rw [mul_pow,hu,hz,map_mul]⟩
    by_contra! hn
    exact h₁ ((kramer_odd_pair_square v hv d he h x y hn).elim id hs.mpr)

end SelmerRank.HigherRecord

