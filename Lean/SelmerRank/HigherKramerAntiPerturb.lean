import SelmerRank.HigherKramerRamifiedSquare
import SelmerRank.HigherKramerAntiSquare

/-! A small perturbation along the anti-invariant axis preserves
the square class of a unit in the quadratic field. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerAntiPerturbChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_anti_perturb (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (x y : F) (hx : w x = 1) (hy : w ((finiteUnitsMap v d).val*y^2) < 1) :
    ∃ z : QuadraticField (finiteUnitsMap v d) h, z ≠ 0 ∧
      algebraMap F _ x + algebraMap F _ y * quadraticRoot (finiteUnitsMap v d) h =
        algebraMap F _ x * z^2 := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let r := quadraticRoot a h
  have h₁ : x ≠ 0 := (w).ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  by_cases hz : y = 0
  · exact ⟨1,one_ne_zero,by simp [hz]⟩
  obtain ⟨m,n,_,hm,hn⟩ := kramer_ramified_square v hv 1 (y/x) a.val (map_one _)
    ⟨1,one_pow _⟩ (div_ne_zero hz h₁) (by rw [div_pow,←mul_div_assoc,map_div₀,map_pow,hx,one_pow,div_one]; exact hy)
  have h₂ : (i m+i n*r)^2 = 1+i (y/x)*r := by
    rw [←hn,map_mul,map_mul,map_ofNat,show (i m+i n*r)^2 =
        (i m)^2+(i n)^2*r^2+2*i m*i n*r by ring,
      show r^2 = i a.val from quadraticRoot_sq a h]
    rw [←map_pow,←map_pow,mul_comm (i (n^2)),←map_mul,←map_add,hm,map_one]
  refine ⟨i m+i n*r,?_,?_⟩
  · intro e
    rw [e,zero_pow (by decide)] at h₂
    have hh : (i (y/x)*r)^2 = 1 := by rw [show i (y/x)*r = -1 by linear_combination -h₂]; ring
    rw [mul_pow,show r^2 = i a.val from quadraticRoot_sq a h,←map_pow,←map_mul,←map_one i] at hh
    have he := i.injective hh
    rw [div_pow,div_mul_eq_mul_div,mul_comm (y^2),div_eq_iff (pow_ne_zero _ h₁),one_mul] at he
    rw [he,map_pow,hx,one_pow] at hy
    exact lt_irrefl _ hy
  · rw [h₂,map_div₀,mul_add,mul_one,←mul_assoc,mul_div_cancel₀ _ ((map_ne_zero i).mpr h₁)]

end SelmerRank.HigherRecord

