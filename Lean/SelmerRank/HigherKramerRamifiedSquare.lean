import SelmerRank.HigherKramerNearUnit

/-! A quadratic expression with square unit constant term
and a small ramified part has a square root in the extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerRamifiedSquareChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_ramified_square (hv : (6:𝓞 K) ∉ v.asIdeal)
    (a b u : F) (ha : w a = 1) (hs : ∃ s : F, s^2 = a)
    (hb : b ≠ 0) (hu : w (u*b^2) < 1) :
    ∃ m n : F, n ≠ 0 ∧ m^2+u*n^2 = a ∧ 2*m*n = b := by
  have h₂ := (localTame_constants v hv).1
  obtain ⟨x,hx⟩ := kramer_square_perturb v hv a (u*b^2) (by rw [ha,one_pow]; exact hu)
  have h₁ : w (x-a) < 1 ∨ w (x+a) < 1 := by
    have h₃ : w ((x-a)*(x+a)) < 1 := by
      rw [show (x-a)*(x+a) = -(u*b^2) by linear_combination hx,(w).map_neg]
      exact hu
    rw [map_mul] at h₃
    by_contra! he
    exact h₃.not_ge (one_le_mul_of_one_le_of_one_le he.1 he.2)
  obtain ⟨y,hy,hya⟩ : ∃ y : F, y^2 = a^2-u*b^2 ∧ w (y-a) < 1 := by
    rcases h₁ with h|h
    · exact ⟨x,hx,h⟩
    · exact ⟨-x,by rw [neg_sq,hx],by rw [show -x-a = -(x+a) by ring,(w).map_neg]; exact h⟩
  obtain ⟨h₄,z,_,hz⟩ := kramer_near_unit v hv a ((y-a)/2) ha (by rw [map_div₀,h₂,div_one]; exact hya)
  obtain ⟨s,hs⟩ := hs
  let m := s*z
  have hm : m^2 = (a+y)/2 := by rw [show m = s*z from rfl,mul_pow,hs,←hz]; ring
  have hm₀ : m ≠ 0 := by
    intro e
    rw [hz,←hs,←mul_pow,show s*z = m from rfl,e,zero_pow (by decide),map_zero] at h₄
    exact zero_ne_one h₄
  let n := b/(2*m)
  have hn : n ≠ 0 := div_ne_zero hb (mul_ne_zero (by norm_num) hm₀)
  refine ⟨m,n,hn,?_,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hm₀)⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hm₀)
  unfold n
  field_simp
  linear_combination (4*m^2 + 2*(y-a))*hm + hy

end SelmerRank.HigherRecord

