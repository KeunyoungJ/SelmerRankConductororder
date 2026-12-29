import SelmerRank.HigherKramerAntiScaled
import SelmerRank.HigherKramerOddCenter
import SelmerRank.HigherKramerRamifiedSigns

/-! The ramified pair has explicit norm dimension according to
the tangent factors before or after twisting to unit separation. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerAntiFormulaChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_anti_formula (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (p : LocalIntegers v × LocalIntegers v) (hd : (localEquation v p).Δ ≠ 0)
    (hp : localPrimitive v p) (r t : F) (hr : shortRhs (localEquation v p) r = 0)
    (hD : -3*r^2-4*(p.1:F) = (finiteUnitsMap v d).val*t^2)
    (hC : ∃ z : F, z^2 = 3*r^2+(p.1:F)) :
    let a := finiteUnitsMap v d
    let x := if w r = 1 then r else r/a.val
    let A := if w r = 1 then (p.1:F) else (p.1:F)/a.val^2
    quadraticNormDimension a h (localEquation v p) =
      if ∃ u : F, u^2 = 3*x^2+A ∧ ∃ m : F, m^2 = 3*x+2*u then 1 else 0 := by
  let a := finiteUnitsMap v d
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  have h₁ : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  have ht : t ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide),mul_zero] at hD
    rw [localEquation_disc,localDiscriminant] at hd
    apply hd
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = 0
    have hr' : r^3+(p.1:F)*r+(p.2:F) = 0 := hr
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr']
    linear_combination 16*(3*r^2+(p.1:F))^2*hD
  have h₂ : ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:F)) := by
    rw [hD,completionOrder,map_mul,WithZero.log_mul ((w).ne_zero_iff.mpr a.ne_zero)
      ((w).ne_zero_iff.mpr (pow_ne_zero _ ht)),map_pow,WithZero.log_pow,nsmul_eq_mul,h₁,WithZero.log_exp]
    omega
  have h₃ : w r ≤ 1 := by
    by_contra! hn
    have h₄ : w (r^3) ≤ max (w ((p.1:F)*r)) (w (p.2:F)) := by
      rw [show r^3 = -((p.1:F)*r+(p.2:F)) by
        have hr' : r^3+(p.1:F)*r+(p.2:F) = 0 := hr
        linear_combination hr',(w).map_neg]
      exact (w).map_add _ _
    rw [map_pow,map_mul] at h₄
    have h₅ : w r < w r^3 := by
      rw [show (3:ℕ) = 1+2 from rfl,pow_add,pow_one]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans hn) (one_lt_pow₀ hn (by decide))
    exact (max_lt ((mul_le_of_le_one_left zero_le p.1.property).trans_lt h₅)
      (p.2.property.trans_lt (hn.trans h₅))).not_ge h₄
  have h₄ : w (a.val*t^2) ≤ 1 := by
    rw [←hD,sub_eq_add_neg]
    apply ((w).map_add _ _).trans
    have h₅ : w (3:F) = 1 := by
      rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
        (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
    rw [(w).map_neg,map_mul,map_mul,(w).map_neg,h₅,(localTame_constants v hv).2.1,one_mul,one_mul,map_pow]
    exact max_le (pow_le_one₀ zero_le h₃) p.1.property
  have h₅ : w (a.val*t^2) < 1 := lt_of_le_of_ne h₄ (fun e => h₂ (by
    rw [hD,completionOrder,e,←WithZero.exp_zero,WithZero.log_exp]; omega))
  dsimp only
  by_cases hx : w r = 1
  · rw [ite_eq_left hx,ite_eq_left hx]
    have hr' : W.toAffine.Nonsingular r 0 := by
      apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero).mp
      rw [Affine.equation_iff]
      simpa [shortRhs] using hr.symm
    have hb : w (-(3*r/2)) = 1 := by
      rw [(w).map_neg,map_div₀,map_mul,←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v
        (by norm_num),(coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero,hx,
        (localTame_constants v hv).1,one_mul,div_one]
    rw [kramer_anti_index v hv d he h (localEquation v p) r t hr hr' ht hD hb h₅]
    congr 1
    apply propext
    constructor
    · rintro ⟨P,hP⟩
      obtain ⟨u,m,_,hu,hm⟩ := kramer_half_root W r hr hr' P hP
      exact ⟨u,hu,m,hm⟩
    · rintro ⟨u,hu,m,hm⟩
      apply kramer_half_explicit W r _ _ hr' 0 u m
      · simp
      · change u^2 = r^2+r*r+r^2+(p.1:F)
        linear_combination hu
      · simp
      · linear_combination hm
  rw [ite_eq_right hx,ite_eq_right hx]
  obtain ⟨z,hz⟩ := hC
  have h₆ : completionOrder v r = 1 := kramer_odd_center v hv p hp r hr (lt_of_le_of_ne h₃ hx) h₂
    (by rw [←hz,completionOrder,map_pow,WithZero.log_pow,nsmul_eq_mul]; omega)
  have h₇ : w r = w a.val := by
    have hn : r ≠ 0 := fun e => hx (by rw [e,map_zero]; exact False.elim (by rw [e,completionOrder,map_zero,WithZero.log_zero] at h₆; omega))
    rw [h₁,←WithZero.exp_log ((w).ne_zero_iff.mpr hn)]
    exact congrArg WithZero.exp (by unfold completionOrder at h₆; omega)
  have h₈ : w (a.val*t^2) < w a.val^2 := by
    have hu : w (3*r^2+(p.1:F)) < 1 := by
      rw [show 3*r^2+(p.1:F) = ((3*r)^2-a.val*t^2)/4 by linear_combination -hD/4,
        map_div₀,(localTame_constants v hv).2.1,div_one]
      apply ((w).map_sub _ _).trans_lt
      rw [map_pow,map_mul,h₇]
      exact max_lt (pow_lt_one₀ zero_le ((mul_le_of_le_one_left zero_le
        (by rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
          (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero])).trans_lt (h₇ ▸ lt_of_le_of_ne h₃ hx)) (by decide)) h₅
    have hZ : w (3*r^2+(p.1:F)) ≤ w a.val^2 := by
      rw [←hz,map_pow]
      have hZ' : w z < 1 := by
        by_contra! e
        rw [←hz,map_pow] at hu
        exact hu.not_ge (one_le_pow₀ e)
      apply pow_le_pow_left₀ zero_le _ _
      rw [h₁]
      by_cases e : z = 0
      · rw [e,map_zero]; exact zero_le
      rw [←WithZero.exp_log ((w).ne_zero_iff.mpr e),WithZero.exp_le_exp]
      rw [←WithZero.exp_log ((w).ne_zero_iff.mpr e),←WithZero.exp_zero,WithZero.exp_lt_exp] at hZ'
      omega
    rw [←hD,show -3*r^2-4*(p.1:F) = (3*r)^2 - 4*(3*r^2+(p.1:F)) by ring]
    apply lt_of_le_of_ne (((w).map_sub _ _).trans (max_le ?_ ?_))
    · intro e
      apply h₂
      rw [completionOrder,show w (-3*r^2-4*(p.1:F)) = w a.val^2 by
        rw [show -3*r^2-4*(p.1:F) = (3*r)^2 - 4*(3*r^2+(p.1:F)) by ring]; exact e,
        WithZero.log_pow,nsmul_eq_mul]
      omega
    · rw [map_pow,map_mul,←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
        (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero,one_mul,h₇]
    · rw [map_mul,(localTame_constants v hv).2.1,one_mul]
      exact hZ
  exact kramer_anti_scaled v hv d he h W r t hr ht hD h₇ h₈

end SelmerRank.HigherRecord

