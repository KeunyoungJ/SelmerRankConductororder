import SelmerRank.HigherKramerOddSplit
import SelmerRank.HigherKramerOddFull
import SelmerRank.HigherKramerRamifiedDisplacement
import SelmerRank.HigherKramerEvenDimension

/-! The ramified norm dimension for a separated root and a split close pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerRamifiedSplitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_ramified_split (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0) (hc : w (3*r^2+W.a₄) = 1)
    (hd : w (-3*r^2-4*W.a₄) < 1) (t : F) (ht : t^2 = -3*r^2-4*W.a₄) :
    quadraticNormDimension (finiteUnitsMap v d) h W =
      if ∃ z : F, z^2 = -(3*r/2) then 1 else 2 := by
  let b := -(3*r/2)
  let s := (-r+t)/2
  let u := (-r-t)/2
  let D := -3*r^2-4*W.a₄
  have h₂ := (localTame_constants v hv).1
  have h₄ := (localTame_constants v hv).2.1
  have hb : w b = 1 := by
    have hh : w ((3*r)^2) = 1 := by
      rw [show (3*r)^2 = D+4*(3*r^2+W.a₄) by unfold D; ring,
        (w).map_add_eq_of_lt_right (by rw [map_mul,h₄,hc,one_mul]; exact hd),
        map_mul,h₄,hc,one_mul]
    rw [map_pow] at hh
    rw [show b = -(3*r/2) from rfl,(w).map_neg,map_div₀,h₂,div_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : (2:ℕ) ≠ 0)).mp hh
  have ht' : w t < 1 := by
    by_contra! hz
    rw [←ht,map_pow] at hd
    exact hd.not_ge (one_le_pow₀ hz)
  have hs : shortRhs W s = 0 := by
    unfold shortRhs at hr ⊢
    unfold s
    linear_combination hr + (t-3*r)/8*ht
  have he' : r+s+u = 0 := by unfold s u; ring
  have hu : s-u = t := by unfold s u; ring
  have hu' : w (s-u) < 1 := hu.symm ▸ ht'
  have hne : s ≠ u := by
    intro e
    have hz : t = 0 := hu.symm.trans (sub_eq_zero.mpr e)
    have h₁ : W.Δ = -16*(4*W.a₄^3+27*W.a₆^2) := by
      simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      ring
    apply W.Δ'.ne_zero
    change W.Δ = 0
    rw [h₁,show W.a₆ = -(r^3+W.a₄*r) by unfold shortRhs at hr; linear_combination hr]
    rw [hz,zero_pow (by decide)] at ht
    linear_combination -16*(3*r^2+W.a₄)^2*ht
  obtain ⟨h₁,z,hz,hz'⟩ := kramer_near_unit v hv b (t/2) hb (by rw [map_div₀,h₂,div_one]; exact ht')
  rw [show b+t/2 = s-r by unfold b s; ring] at h₁ hz'
  by_cases hbs : ∃ x : F, x^2 = -(3*r/2)
  · rw [ite_eq_left hbs]
    obtain ⟨x,hx⟩ := hbs
    obtain ⟨P,hP⟩ := kramer_ramified_displacement v hv d he h W r s u hr hs he' h₁ hu'
      ⟨x*z,by rw [mul_pow,hx,hz']⟩
    have h₃ := kramer_non_double_norm v hv _ h W P hP
    have h₅ := kramer_odd_split v hv d (by rw [he]; decide) h W r s u hr hs h₁ hu' he'
    omega
  rw [ite_eq_right hbs]
  apply kramer_odd_full v hv d he h W r s u hr hs he' h₁ hu' hne
  intro x hx
  apply hbs
  exact ⟨x/z,by rw [div_pow,hx,hz',mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]⟩

end SelmerRank.HigherRecord

