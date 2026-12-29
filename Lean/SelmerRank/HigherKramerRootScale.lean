import SelmerRank.HigherKramerScaledPair
import SelmerRank.HigherKramerRamifiedSigns

/-! A primitive short cubic with three rational roots has maximal
root distance of order zero or one. Its three distances cannot
all be equal outside the good and twisted good loci. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerRootScaleChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_triple_scale (hv : (6:𝓞 K) ∉ v.asIdeal)
    (p : LocalIntegers v × LocalIntegers v) (hp : localPrimitive v p)
    (hd : w (localEquation v p).Δ < 1)
    (hg : ¬ (p.1 ∈ localResidueIdeal v 2 ∧ p.2 ∈ localResidueIdeal v 3 ∧
      w (localEquation v p).Δ = residueThreshold 6))
    (r s t : F) (hr : shortRhs (localEquation v p) r = 0)
    (hs : shortRhs (localEquation v p) s = 0) (ht : shortRhs (localEquation v p) t = 0)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (h₁ : w (r-t) ≤ w (r-s)) (h₂ : w (s-t) ≤ w (r-s)) :
    (w (r-s) = 1 ∨ w (r-s) = WithZero.exp (-1)) ∧
      (w (r-t) < w (r-s) ∨ w (s-t) < w (r-s)) := by
  change r^3+(p.1:F)*r+(p.2:F) = 0 at hr
  change s^3+(p.1:F)*s+(p.2:F) = 0 at hs
  change t^3+(p.1:F)*t+(p.2:F) = 0 at ht
  have hk (x y : F) (hx : x^3+(p.1:F)*x+(p.2:F) = 0)
      (hy : y^3+(p.1:F)*y+(p.2:F) = 0) (hn : x ≠ y) :
      x^2+x*y+y^2+(p.1:F) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [mul_zero]
    linear_combination hx-hy
  have hsum : r+s+t = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hst)
    rw [mul_zero]
    linear_combination hk r s hr hs hrs - hk r t hr ht hrt
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
  have hx (x : F) (h : x^3+(p.1:F)*x+(p.2:F) = 0) : w x ≤ 1 := by
    by_contra! hn
    have ha : w (x^3) ≤ max (w ((p.1:F)*x)) (w (p.2:F)) := by
      rw [show x^3 = -((p.1:F)*x+(p.2:F)) by linear_combination h,(w).map_neg]
      exact (w).map_add _ _
    rw [map_pow,map_mul] at ha
    have h₅ : w x < w x^3 := by
      rw [show (3:ℕ) = 1+2 from rfl,pow_add,pow_one]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans hn) (one_lt_pow₀ hn (by decide))
    exact (max_lt ((mul_le_of_le_one_left zero_le p.1.property).trans_lt h₅)
      (p.2.property.trans_lt (hn.trans h₅))).not_ge ha
  have h₄ : w (r-s) ≤ 1 := ((w).map_sub _ _).trans (max_le (hx _ hr) (hx _ hs))
  have h₅ : w r ≤ w (r-s) := by
    have ha := ((w).map_add (r-s) (r-t)).trans (max_le le_rfl h₁)
    rw [show r-s+(r-t) = 3*r by linear_combination -hsum,map_mul,h₃,one_mul] at ha
    exact ha
  have h₆ : w s ≤ w (r-s) := by
    have ha := ((w).map_sub r (r-s)).trans (max_le h₅ le_rfl)
    simpa using ha
  have h₇ (n : ℕ) (h : w (r-s) ≤ residueThreshold n) :
      p.1 ∈ localResidueIdeal v (2*n) ∧ p.2 ∈ localResidueIdeal v (3*n) := by
    have ha : w (p.1:F) ≤ residueThreshold (2*n) := by
      rw [show (p.1:F) = -(r^2+r*s+s^2) by linear_combination hk r s hr hs hrs,
        (w).map_neg,show 2*n = n+n by omega,←residueThreshold_mul]
      refine ((w).map_add _ _).trans (max_le (((w).map_add _ _).trans (max_le ?_ ?_)) ?_)
      · rw [map_pow,pow_two]; exact mul_le_mul' (h₅.trans h) (h₅.trans h)
      · rw [map_mul]; exact mul_le_mul' (h₅.trans h) (h₆.trans h)
      · rw [map_pow,pow_two]; exact mul_le_mul' (h₆.trans h) (h₆.trans h)
    refine ⟨(mem_localResidueIdeal v _ _).mpr ha,(mem_localResidueIdeal v _ _).mpr ?_⟩
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr,(w).map_neg]
    apply ((w).map_add _ _).trans
    rw [map_pow,map_mul]
    refine max_le ?_ ?_
    · rw [←residueThreshold_pow]
      exact pow_le_pow_left₀ zero_le (h₅.trans h) _
    · rw [show 3*n = 2*n+n by omega,←residueThreshold_mul]
      exact mul_le_mul' ha (h₅.trans h)
  have h₈ : w (r-s) = 1 ∨ w (r-s) = WithZero.exp (-1) := by
    have h : ¬ w (r-s) ≤ residueThreshold 2 := fun he =>
      hp.elim (fun hz => hz (h₇ _ he).1) (fun hz => hz (h₇ _ he).2)
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr (sub_ne_zero.mpr hrs)),residueThreshold,
      WithZero.exp_le_exp] at h
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr (sub_ne_zero.mpr hrs)),←WithZero.exp_zero,
      WithZero.exp_le_exp] at h₄
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr (sub_ne_zero.mpr hrs)),←WithZero.exp_zero]
    exact (show (w (r-s)).log = 0 ∨ (w (r-s)).log = -1 by omega).imp
      (congrArg WithZero.exp) (congrArg WithZero.exp)
  refine ⟨h₈,?_⟩
  by_contra! hn
  have hΔ : (localEquation v p).Δ = (4*(r-s)*(r-t)*(s-t))^2 := by
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.1:F) = -(r^2+r*s+s^2) by linear_combination hk r s hr hs hrs,
      show (p.2:F) = r*s*(r+s) by linear_combination hr-r*hk r s hr hs hrs,
      show t = -(r+s) by linear_combination hsum]
    ring
  have hΔ' : w (localEquation v p).Δ = w (r-s)^6 := by
    rw [hΔ,map_pow,map_mul,map_mul,map_mul,(localTame_constants v hv).2.1,one_mul,
      le_antisymm h₁ hn.1,le_antisymm h₂ hn.2,mul_assoc,←pow_three,←pow_mul]
  rcases h₈ with h|h
  · rw [hΔ',h,one_pow] at hd
    exact lt_irrefl _ hd
  · obtain ⟨ha,hb⟩ := h₇ 1 (by rw [h]; exact le_rfl)
    apply hg
    refine ⟨ha,hb,?_⟩
    rw [hΔ',h,←WithZero.exp_nsmul,nsmul_eq_mul]
    rfl

end SelmerRank.HigherRecord

