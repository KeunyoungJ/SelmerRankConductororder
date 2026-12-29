import SelmerRank.HigherKramerRamifiedSecant
import SelmerRank.HigherKramerRamifiedSquare

/-! For separated roots with square unit difference, a ramified
displacement from a close root produces a norm outside the doubles. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerRamifiedDisplacementChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_ramified_displacement (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r s t : F) (hr : shortRhs W r = 0) (hs : shortRhs W s = 0) (he' : r+s+t = 0)
    (hb : w (s-r) = 1) (hu : w (s-t) < 1) (h₁ : ∃ z : F, z^2 = s-r) :
    ∃ P : (W⁄(QuadraticField (finiteUnitsMap v d) h)).toAffine.Point,
      ∀ Q, 2 • Q ≠ ellipticNorm W P := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let b := s-r
  let c := s-t
  have ha : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  have h₂ := (localTame_constants v hv).1
  obtain ⟨j,hj,hj'⟩ : ∃ x : F, w x = 1 ∧ x^2*a.val + b*c ≠ 0 := by
    by_cases e : a.val+b*c = 0
    · refine ⟨2,h₂,?_⟩
      intro e'
      exact a.ne_zero (by linear_combination e'/3 - e/3)
    · exact ⟨1,map_one _,by rw [one_pow,one_mul]; exact e⟩
  let u := j^2*a.val
  let z := i j * quadraticRoot a h
  have hU : w u = WithZero.exp (-1) := by
    rw [show u = j^2*a.val from rfl,map_mul,map_pow,hj,one_pow,one_mul,ha]
  have hn : u ≠ 0 := (w).ne_zero_iff.mp (hU.trans_ne WithZero.exp_ne_zero)
  have hZ : z^2 = i u := by
    rw [show z = i j * quadraticRoot a h from rfl,mul_pow,quadraticRoot_sq,←map_pow,←map_mul]
  have hz : z ≠ 0 := fun e => (map_ne_zero i).mpr hn (by rw [←hZ,e]; simp)
  have ht : ∀ y : F, y^2 ≠ -u := by
    intro y hy
    have hw := congrArg (w) hy
    rw [map_pow,(w).map_neg,hU] at hw
    have hh := congrArg WithZero.log hw
    rw [WithZero.log_pow,WithZero.log_exp,nsmul_eq_mul] at hh
    omega
  have hu' : w c ≤ w u := by
    by_cases e : c = 0
    · rw [e,map_zero]; exact zero_le
    rw [hU,←WithZero.exp_log ((w).ne_zero_iff.mpr e),WithZero.exp_le_exp]
    change w c < 1 at hu
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr e),←WithZero.exp_zero,WithZero.exp_lt_exp] at hu
    omega
  have hB : w (1+b*c/u) ≤ 1 := by
    apply ((w).map_add _ _).trans
    rw [map_one,map_div₀,map_mul,show w b = 1 from hb,one_mul]
    exact max_le le_rfl ((div_le_one₀ ((w).pos_iff.mpr hn)).mpr hu')
  have hB' : 1+b*c/u ≠ 0 := by
    rw [show 1+b*c/u = (u+b*c)/u by field_simp]
    exact div_ne_zero hj' hn
  obtain ⟨hA,q,_,hq⟩ := kramer_near_unit v hv b c hb hu
  obtain ⟨e,he'₁⟩ := h₁
  have hA' : ∃ p : F, p^2 = b+c := ⟨e*q,by rw [mul_pow,he'₁,hq]⟩
  obtain ⟨m,n,hn',hm,hn''⟩ := kramer_ramified_square v hv _ _ u hA hA' hB'
    (by
      rw [map_mul,map_pow]
      refine (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hB)).trans_lt ?_
      rw [hU,←WithZero.exp_zero,WithZero.exp_lt_exp]
      norm_num)
  let y := z*(i m+i n*z)
  have h₁' : s ≠ r := fun e => (w).ne_zero_iff.mp (hb.trans_ne one_ne_zero) (sub_eq_zero.mpr e)
  have h₂' : s^2+s*r+r^2+W.a₄ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h₁')
    rw [mul_zero]
    unfold shortRhs at hr hs
    linear_combination hs - hr
  have hf (x : L) : shortRhs (W⁄L) x = (x-i r)*(x-i s)*(x-i t) := by
    have hz₁ := congrArg i hr
    have hz₂ := congrArg i h₂'
    have hz₃ := congrArg i he'
    simp only [shortRhs,map_add,map_mul,map_pow,map_zero] at hz₁ hz₂ hz₃
    change x^3+i W.a₄*x+i W.a₆ = _
    linear_combination hz₁+(x-i r)*hz₂+(x-i r)*(x-i s)*hz₃
  have hy : y^2 = shortRhs (W⁄L) (i s+z) := by
    rw [hf]
    have h₃ := congrArg i hm
    have h₄ : 2*m*n*u = u+b*c := by
      rw [hn'',add_mul,one_mul,div_mul_cancel₀ _ hn]
    have h₅ := congrArg i h₄
    unfold b c at h₃ h₅
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat] at h₃ h₅
    unfold y
    rw [mul_pow,hZ]
    linear_combination i u*h₃ + z*h₅ + (i u*(i n)^2-(i s-i r)-(i s-i t)-z) * hZ
  exact kramer_ramified_secant a h W s hs z hz u n hn' ht hZ
    (fun σ hσ => by unfold z; rw [map_mul,σ.commutes,quadraticRoot_aut_neg a h σ hσ,mul_neg])
    y hy ⟨m,rfl⟩

end SelmerRank.HigherRecord

