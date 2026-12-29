import SelmerRank.HigherKramerOddTwo
import SelmerRank.HigherKramerOddPerturb

/-! If the derivative at a rational root is unusually small, the third root is isolated and has a closer complementary pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddEvenDistanceChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_even_distance (hv : (2:LocalResidue v) ≠ 0)
    (W : WeierstrassCurve F) [W.IsShortNF] (r : F) (hr : shortRhs W r = 0)
    (h : w (3*r^2+W.a₄) < w (-3*r^2-4*W.a₄)) :
    ∃ s : F, shortRhs W s = 0 ∧
      w (-3*s^2-4*W.a₄) < w (3*s)^2 ∧ (2:ℤ) ∣ completionOrder v (-3*s^2-4*W.a₄) := by
  let C := 3*r^2+W.a₄
  let D := -3*r^2-4*W.a₄
  have h₄ := kramer_odd_v4 v hv
  have h₂ := kramer_odd_v2 v hv
  have h₁ : w (3*r)^2 = w D := by
    rw [←map_pow,show (3*r)^2 = D+4*C by unfold D C; ring,
      (w).map_add_eq_of_lt_left (by rw [map_mul,h₄,one_mul]; exact h)]
  obtain ⟨u,hu⟩ := kramer_odd_perturb v hv (3*r) (4*C)
    (by rw [h₁,map_mul,h₄,one_mul]; exact h)
  have ht : u^2 = D := by rw [hu]; unfold C D; ring
  have hp : (3*r+u)*(3*r-u) = 4*C := by rw [←sq_sub_sq,hu]; ring
  have h₅ : w (3*r+u) < w (3*r) ∨ w (3*r-u) < w (3*r) := by
    by_contra! e
    have ha := mul_le_mul' e.1 e.2
    rw [←pow_two,h₁,←map_mul,hp,map_mul,h₄,one_mul] at ha
    exact h.not_ge ha
  have hh : ∃ t : F, t^2 = D ∧ w (3*r+t) < w (3*r) := by
    rcases h₅ with h₅|h₅
    · exact ⟨u,ht,h₅⟩
    exact ⟨-u,by rw [neg_sq]; exact ht,by rw [←sub_eq_add_neg]; exact h₅⟩
  obtain ⟨t,ht,h₅⟩ := hh
  let s := (-r+t)/2
  let b := (3*r+t)/2
  have hb : w b < w (3*r) := by unfold b; rw [map_div₀,h₂,div_one]; exact h₅
  have h₃ : w (3:F) ≤ 1 := by
    have he : w ((3:LocalIntegers v):F) ≤ 1 := (3:LocalIntegers v).property
    change w ((LocalIntegers v).subtype 3) ≤ 1 at he
    rw [map_ofNat] at he
    exact he
  have h₆ : w (3*s) = w (3*r) := by
    rw [show 3*s = -(2*(3*r))+3*b by unfold s b; ring,
      (w).map_add_eq_of_lt_left (by
        rw [(w).map_neg,map_mul (w) 2,h₂,one_mul,map_mul]
        exact (mul_le_of_le_one_left zero_le h₃).trans_lt hb),(w).map_neg,map_mul,h₂,one_mul]
  have h₇ : -3*s^2-4*W.a₄ = b^2 := by unfold s b D at *; linear_combination -ht
  refine ⟨s,?_,?_,?_⟩
  · unfold shortRhs at hr ⊢
    unfold D at ht
    unfold s
    linear_combination hr + (t-3*r)/8*ht
  · rw [h₇,map_pow,h₆]
    exact pow_lt_pow_left₀ hb zero_le (by decide)
  · rw [completionOrder,h₇,map_pow,WithZero.log_pow,nsmul_eq_mul]
    omega

end SelmerRank.HigherRecord
