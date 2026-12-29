import SelmerRank.HigherKramerPairTranslate
import SelmerRank.HigherKramerOddCriterion
import SelmerRank.HigherKramerNearUnit

/-! In the isolated root case the obstruction to the half criterion
is a nonsquare value of the remaining quadratic factor near its midpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerPairCriterionChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_pair_criterion (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] (r : F) (hr : shortRhs W r = 0)
    (b : F) (hb : b = 1 ∨ b = (finiteUnitsMap v d).val)
    (hB : w (-(3*(r/b)/2)) = 1)
    (hD : w (-3*r^2-4*W.a₄) < w b^2)
    (hn : ∀ z : F, z^2 ≠ -3*r^2-4*W.a₄) :
    TameHalfCondition v d h W r ↔
      ∀ z : F, w z^2 ≤ w ((-3*r^2-4*W.a₄)/4) →
      (∃ y : QuadraticField (finiteUnitsMap v d) h, y^2 =
        algebraMap F _ (-(3*(r/b)/2)*(z^2-(-3*r^2-4*W.a₄)/4))) →
      ∃ t : F, t^2 = z^2-(-3*r^2-4*W.a₄)/4 := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let D := (-3*r^2-4*W.a₄)/4
  let B := -(3*(r/b)/2)
  have h₁ : b ≠ 0 := hb.elim (fun e => e ▸ one_ne_zero) (fun e => e ▸ a.ne_zero)
  have h₂ : ∃ u : L, u^2 = i b := by
    rcases hb with hb|hb
    · exact ⟨1,by rw [hb,map_one,one_pow]⟩
    · exact ⟨quadraticRoot a h,by rw [hb]; exact quadraticRoot_sq a h⟩
  obtain ⟨u,hu⟩ := h₂
  have hu' : u ≠ 0 := fun e => (map_ne_zero i).mpr h₁ (by rw [←hu,e,zero_pow (by decide)])
  have h₃ : w D < w b^2 := by
    unfold D
    rw [map_div₀,(localTame_constants v hv).2.1,div_one]
    exact hD
  have h₄ (x : F) : x^2+x*r+r^2+W.a₄ = (x+r/2)^2-D := by unfold D; ring
  have h₅ (x : F) : shortRhs W x = (x-r)*((x+r/2)^2-D) := by
    rw [←h₄]
    unfold shortRhs at hr ⊢
    linear_combination hr
  have h₆ (x : F) (hx : w (x+r/2)^2 ≤ w D) :
      ∃ m : L, m ≠ 0 ∧ i (x-r) = i B*m^2 := by
    have he : w ((x+r/2)/b) < 1 := by
      rw [map_div₀,div_lt_iff₀ ((w).pos_iff.mpr h₁),one_mul]
      by_contra! hn
      exact (hx.trans_lt h₃).not_ge (pow_le_pow_left₀ zero_le hn _)
    obtain ⟨_,m,hm,hm'⟩ := kramer_near_unit v hv B ((x+r/2)/b) hB he
    refine ⟨i m * u,mul_ne_zero ((map_ne_zero i).mpr hm) hu',?_⟩
    rw [mul_pow,←map_pow,hu,←mul_assoc,←map_mul,←map_mul,←hm']
    congr 1
    unfold B
    field_simp
    ring
  have h₇ (x : F) (hx : w (x+r/2)^2 ≤ w D) :
      (∃ y : L, y^2 = i (shortRhs W x)) ↔ (∃ y : L, y^2 = i (B*((x+r/2)^2-D))) := by
    obtain ⟨m,hm,hm'⟩ := h₆ x hx
    rw [h₅,map_mul,hm',map_mul,mul_right_comm, kramer_sq_mul _ _ hm]
  constructor
  · intro H z hz hy
    have hx : z-r/2+r/2 = z := by ring
    have hz' : w (z-r/2+r/2)^2 ≤ w D := by rw [hx]; exact hz
    have hh := (h₇ (z-r/2) hz').mpr (by rw [hx]; exact hy)
    have hp := (H _ hh).2
    rw [h₄,hx] at hp
    exact hp
  · intro H x hh
    have hp : ∃ t : F, t^2 = (x+r/2)^2-D := by
      by_cases hz : w (x+r/2)^2 ≤ w D
      · exact H _ hz ((h₇ _ hz).mp hh)
      exact kramer_square_perturb v hv _ _ (not_le.mp hz)
    obtain ⟨t,ht⟩ := hp
    refine ⟨?_,t,ht.trans (h₄ x).symm⟩
    by_cases ht' : t = 0
    · apply (hn (2*(x+r/2))).elim
      rw [ht',zero_pow (by decide)] at ht
      unfold D at ht
      linear_combination -4*ht
    obtain ⟨y,hy⟩ := hh
    rw [h₅,←ht,map_mul,map_pow] at hy
    exact ⟨y/i t,by rw [div_pow,hy,mul_div_cancel_right₀ _ (pow_ne_zero _ ((map_ne_zero i).mpr ht'))]⟩

end SelmerRank.HigherRecord

