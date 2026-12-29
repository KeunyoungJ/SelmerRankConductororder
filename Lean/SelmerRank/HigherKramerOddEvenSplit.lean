import SelmerRank.HigherKramerOddThreeRoots
import SelmerRank.HigherKramerOddTwo

/-! A split cubic whose derivative at a rational root has order two modulo four has two odd root distances when its derivative dominates the pair discriminant. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddEvenSplitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_even_split (hv : (2:LocalResidue v) ≠ 0)
    (a : Kˣ) (he : ordPrime K v a = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v a).val)
    (W : WeierstrassCurve F) [W.IsShortNF] (hd : W.Δ ≠ 0)
    (r : F) (hr : shortRhs W r = 0) (t : F)
    (ht : t^2 = -3*r^2-4*W.a₄)
    (hc : w (3*r^2+W.a₄) = max (w (3*r)^2) (w (-3*r^2-4*W.a₄)))
    (ho : ¬ (4:ℤ) ∣ completionOrder v (3*r^2+W.a₄)) :
    quadraticNormDimension (finiteUnitsMap v a) h W = 2 := by
  let x := (-r+t)/2
  let y := (-r-t)/2
  have hx : shortRhs W x = 0 := by
    unfold shortRhs at hr ⊢
    unfold x
    linear_combination hr + (t-3*r)/8*ht
  have hy : shortRhs W y = 0 := by
    unfold shortRhs at hr ⊢
    unfold y
    linear_combination hr + (-t-3*r)/8*ht
  have hh : (x-r)*(y-r) = 3*r^2+W.a₄ := by unfold x y; linear_combination -ht/4
  have h₁ : x-r ≠ 0 := by
    intro e
    rw [←hh,e,zero_mul,completionOrder,map_zero,WithZero.log_zero,neg_zero] at ho
    exact ho (dvd_zero _)
  have h₂ : y-r ≠ 0 := by
    intro e
    rw [←hh,e,mul_zero,completionOrder,map_zero,WithZero.log_zero,neg_zero] at ho
    exact ho (dvd_zero _)
  have h₃ : x ≠ y := by
    intro e
    have h₄ : t = 0 := by unfold x y at e; linear_combination e
    apply hd
    have hΔ : W.Δ = (4*(3*r^2+W.a₄))^2*(-3*r^2-4*W.a₄) := by
      simp [WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
      rw [show W.a₆ = -(r^3+W.a₄*r) by unfold shortRhs at hr; linear_combination hr]
      ring
    rw [hΔ,←ht,h₄,zero_pow (by decide),mul_zero]
  have h₄ : w (x-r)^2 ≤ w (3*r^2+W.a₄) := by
    rw [hc,←ht,map_pow,show x-r = (t-3*r)/2 by unfold x; ring,map_div₀,kramer_odd_v2 v hv,div_one]
    rcases le_total (w t) (w (3*r)) with h|h
    · exact le_trans (pow_le_pow_left₀ zero_le (((w).map_sub _ _).trans (max_le h le_rfl)) _) (le_max_left _ _)
    · exact le_trans (pow_le_pow_left₀ zero_le (((w).map_sub _ _).trans (max_le le_rfl h)) _) (le_max_right _ _)
  have h₅ : w (y-r)^2 ≤ w (3*r^2+W.a₄) := by
    rw [hc,←ht,map_pow,show y-r = -(t+3*r)/2 by unfold y; ring,map_div₀,kramer_odd_v2 v hv,div_one,(w).map_neg]
    rcases le_total (w t) (w (3*r)) with h|h
    · exact le_trans (pow_le_pow_left₀ zero_le (((w).map_add _ _).trans (max_le h le_rfl)) _) (le_max_left _ _)
    · exact le_trans (pow_le_pow_left₀ zero_le (((w).map_add _ _).trans (max_le le_rfl h)) _) (le_max_right _ _)
  have h₆ : w (x-r)^2 = w (3*r^2+W.a₄) := by
    rw [←hh,map_mul,pow_two] at h₄ h₅ ⊢
    exact le_antisymm h₄ (mul_le_mul' le_rfl (le_of_mul_le_mul_right h₅ ((w).pos_iff.mpr h₂)))
  have h₇ : w (y-r)^2 = w (3*r^2+W.a₄) := by
    rw [←hh,map_mul,pow_two] at h₄ h₅ ⊢
    exact le_antisymm h₅ (mul_le_mul' (le_of_mul_le_mul_left h₄ ((w).pos_iff.mpr h₁)) le_rfl)
  apply kramer_odd_three_roots v a he h hv W hd x y r hx hy hr h₃ (sub_ne_zero.mp h₁) (sub_ne_zero.mp h₂)
  · rw [completionOrder,←h₆,WithZero.log_pow,nsmul_eq_mul] at ho
    unfold completionOrder
    omega
  · rw [completionOrder,←h₇,WithZero.log_pow,nsmul_eq_mul] at ho
    unfold completionOrder
    omega

end SelmerRank.HigherRecord
