import SelmerRank.HigherKramerOddEvenDimension
import SelmerRank.HigherKramerQuotient
import SelmerRank.HigherHilbertIndex

/-! Rescale a short equation whose two close roots are separated from the third by an even order. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddEvenScaleChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_even_scale (hv : (2:LocalResidue v) ≠ 0)
    (a : Kˣ) (he : ordPrime K v a = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v a).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (r : F) (hr : shortRhs W r = 0)
    (hs : (2:ℤ) ∣ completionOrder v (3*r))
    (hd : w (-3*r^2-4*W.a₄) < w (3*r)^2)
    (ho : (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄)) :
    quadraticNormDimension (finiteUnitsMap v a) h W = 1 := by
  let D := -3*r^2-4*W.a₄
  have hn : 3*r ≠ 0 := by
    intro e
    rw [e,map_zero,zero_pow (by decide)] at hd
    exact hd.not_ge zero_le
  obtain ⟨n,hn'⟩ := hs
  let u := (finiteUnitsMap v (globalUniformizer v)) ^ n
  have hu : w u.val ^ 2 = w (3*r) := by
    rw [show u = _ from rfl,hilbert_uniformizer_value,←WithZero.exp_nsmul,nsmul_eq_mul,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr hn),WithZero.exp_injective.eq_iff]
    unfold completionOrder at hn'
    omega
  let C : VariableChange F := ⟨u,0,0,0⟩
  let V := C • W
  let : V.IsElliptic := inferInstanceAs (C • W).IsElliptic
  let : V.IsShortNF := by constructor <;> simp [V,C,variableChange_a₁,variableChange_a₂,variableChange_a₃]
  let s := r/u.val^2
  have h₄ : V.a₄ = W.a₄/u.val^4 := by
    simp [V,C,variableChange_a₄]
    field_simp
  have h₆ : V.a₆ = W.a₆/u.val^6 := by
    simp [V,C,variableChange_a₆]
    field_simp
  have hr' : shortRhs V s = 0 := by
    rw [shortRhs,h₄,h₆]
    unfold s
    unfold shortRhs at hr
    field_simp
    linear_combination hr
  have he' : w (3*s) = 1 := by
    rw [show 3*s = (3*r)/u.val^2 by unfold s; ring,map_div₀,map_pow,hu,
      div_self ((w).ne_zero_iff.mpr hn)]
  have hD : -3*s^2-4*V.a₄ = D/u.val^4 := by rw [h₄]; unfold D s; ring
  have hd' : w (-3*s^2-4*V.a₄) < 1 := by
    rw [hD,map_div₀,map_pow,show (4:ℕ)=2*2 by rfl,pow_mul,hu,
      div_lt_iff₀ (pow_pos ((w).pos_iff.mpr hn) _),one_mul]
    exact hd
  have hc' : w (3*s^2+V.a₄) = 1 := by
    have h₀ : w ((3*s)^2) = 1 := by rw [map_pow,he',one_pow]
    rw [show 3*s^2+V.a₄ = ((3*s)^2-(-3*s^2-4*V.a₄))/4 by ring,
      map_div₀,kramer_odd_v4 v hv,div_one,sub_eq_add_neg,
      (w).map_add_eq_of_lt_left (by rw [(w).map_neg,h₀]; exact hd'),h₀]
  have ho' : (2:ℤ) ∣ completionOrder v (-3*s^2-4*V.a₄) := by
    have hD₀ : D ≠ 0 := by
      intro hz
      have hh := (C • W).Δ'.ne_zero
      change V.Δ ≠ 0 at hh
      apply hh
      rw [show V.Δ = (4*(3*s^2+V.a₄))^2*(-3*s^2-4*V.a₄) by
        simp [WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
        rw [show V.a₆ = -(s^3+V.a₄*s) by unfold shortRhs at hr'; linear_combination hr']
        ring,hD,hz,zero_div,mul_zero]
    rw [completionOrder,hD,map_div₀,map_pow,WithZero.log_div ((w).ne_zero_iff.mpr hD₀)
      (pow_ne_zero _ ((w).ne_zero_iff.mpr u.ne_zero)),WithZero.log_pow,nsmul_eq_mul]
    unfold completionOrder at ho
    change (2:ℤ) ∣ -(w D).log at ho
    omega
  apply quadratic_dimension_of_card
  rw [←kramer_norm_card_change _ _ W C,kramer_finite_card v _ h _ (C • W).Δ'.ne_zero]
  exact congrArg (fun n : ℕ => (2:ℕ)^n) (kramer_odd_even_dimension v hv a he h V s hr' hc' hd' ho')

end SelmerRank.HigherRecord
