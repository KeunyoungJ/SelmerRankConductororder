import SelmerRank.HigherKramerAntiPerturb
import SelmerRank.HigherKramerOddLift
import SelmerRank.HigherKramerUniqueRoot
import SelmerRank.HigherKramerDerivativeTrace

/-! A rational point with nonsquare unit displacement from the midpoint
of a conjugate pair gives an independent class from the root on the extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerAntiSumChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_anti_sum (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r t : F) (ht : t ≠ 0) (hD : -3*r^2-4*W.a₄ = (finiteUnitsMap v d).val*t^2)
    (hb : w (-(3*r/2)) = 1)
    (hu : w ((finiteUnitsMap v d).val*t^2) < 1)
    (x : F) (y : QuadraticField (finiteUnitsMap v d) h)
    (hx : w (x+r/2) = 1) (hn : ∀ z : F, z^2 ≠ x+r/2)
    (hxy : (W⁄(QuadraticField (finiteUnitsMap v d) h)).toAffine.Nonsingular (algebraMap F _ x) y)
    (s : QuadraticField (finiteUnitsMap v d) h)
    (he' : s = (-algebraMap F _ r+algebraMap F _ t*quadraticRoot (finiteUnitsMap v d) h)/2)
    (hS : (W⁄(QuadraticField (finiteUnitsMap v d) h)).toAffine.Nonsingular s 0) :
    let V := W⁄(QuadraticField (finiteUnitsMap v d) h)
    let P : V.toAffine.Point := .some _ _ hxy
    let Q : V.toAffine.Point := .some _ _ hS
    (∀ X, 2 • X ≠ P) ∧ (∀ X, 2 • X ≠ Q) ∧ (∀ X, 2 • X ≠ P+Q) := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let z := quadraticRoot a h
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  have h₂ := (localTame_constants v hv).1
  have hh : w (a.val*(t/2)^2) < 1 := by
    rw [div_pow,←mul_div_assoc,map_div₀,map_pow,h₂,one_pow,div_one]
    exact hu
  have hS' := shortPoint_equation V _ _ hS
  rw [zero_pow (by decide)] at hS'
  obtain ⟨m,hm,hm'⟩ := kramer_anti_perturb v hv d h _ (-(t/2)) hx
    (by rw [neg_sq]; exact hh)
  obtain ⟨n,hn',hn''⟩ := kramer_anti_perturb v hv d h _ (t/2) hb hh
  change s = (-i r+i t*z)/2 at he'
  change i (x+r/2) + i (-(t/2))*z = i (x+r/2)*m^2 at hm'
  change i (-(3*r/2)) + i (t/2)*z = i (-(3*r/2))*n^2 at hn''
  have h₁ : i x-s = i (x+r/2)*m^2 := by
    rw [←hm',he',map_add,map_div₀,map_neg,map_div₀,map_ofNat]
    ring
  have h₃ : s-i r = i (-(3*r/2))*n^2 := by
    rw [←hn'',he',map_neg,map_div₀,map_mul,map_div₀,map_ofNat,map_ofNat]
    ring
  have h₄ : 3*s^2+V.a₄ = (s-i r)*(i t*z) := by
    have h₅ : (i t*z)^2 = -3*(i r)^2-4*V.a₄ := by
      rw [mul_pow,show z^2 = i a.val from quadraticRoot_sq a h,mul_comm,←map_pow,←map_mul,←hD,
        map_sub,map_mul,map_pow,map_neg,map_mul,map_ofNat,map_ofNat]
      rfl
    rw [he']
    linear_combination h₅ / 4
  have h₆ : ∀ c : L, c^2 ≠ i x-s := by
    intro c hc
    apply kramer_odd_lift v d he h _ hx hn (c/m)
    rw [div_pow,hc,h₁,mul_div_cancel_right₀ _ (pow_ne_zero _ hm)]
  have h₇ : i x ≠ s := by
    intro e
    exact h₆ 0 (by rw [e,sub_self,zero_pow (by decide)])
  have h₈ : ∀ c : L, c^2 ≠ i t*z := kramer_anti_square v d he h t ht
  refine ⟨fun Q hQ => ?_,fun Q hQ => ?_,fun Q hQ => ?_⟩
  · obtain ⟨c,hc⟩ := kramer_double_square V _ hS'.symm _ _ hxy Q hQ
    exact h₆ c hc
  · have ht' : shortRhs V (s-i t*z) = 0 := by
      unfold shortRhs at hS' ⊢
      have hb₁ : 2*s+i r = i t*z := by rw [he']; ring
      linear_combination -hS' - (i t*z)*h₄ + (i t*z)^2*hb₁
    obtain ⟨c,hc⟩ := kramer_double_square V _ ht' _ _ hS Q hQ
    exact h₈ c (by rw [hc]; ring)
  · obtain ⟨hw,hadd⟩ := shortPoint_add_formula V _ _ _ _ hxy hS h₇
    rw [hadd] at hQ
    let m' := (y-0)/(i x-s)
    let z' := m'^2-i x-s
    have h₉ : (i x-s)*(z'-s) = 3*s^2+V.a₄ := by
      apply kramer_derivative_product _ _ _ _ _ _ m' hS'.symm (shortPoint_equation V _ _ hxy)
      · unfold z'; ring
      · unfold m'; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h₇),sub_zero]
      exact h₇
    obtain ⟨c,hc⟩ := kramer_double_square V _ hS'.symm _ _ hw Q hQ
    have hb₀ : -(3*r/2) ≠ 0 := (w).ne_zero_iff.mp (hb.trans_ne one_ne_zero)
    apply kramer_anti_square v d he h ((x+r/2)*t*(-(3*r/2))) (mul_ne_zero (mul_ne_zero ((w).ne_zero_iff.mp
      (hx.trans_ne one_ne_zero)) ht) hb₀) (i (x+r/2)*m*c/n)
    rw [div_pow,div_eq_iff (pow_ne_zero _ hn'),
      mul_pow,mul_pow,show c^2 = z'-s from hc,map_mul,map_mul]
    change i (x+r/2)^2*m^2*(z'-s) = i (x+r/2)*i t*i (-(3*r/2))*z*n^2
    rw [h₁] at h₉
    rw [h₄,h₃] at h₉
    linear_combination i (x+r/2)*h₉

end SelmerRank.HigherRecord

