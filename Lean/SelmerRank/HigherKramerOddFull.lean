import SelmerRank.HigherKramerOddAffine
import SelmerRank.HigherKramerDoubleFull
import SelmerRank.HigherKramerUniqueRoot
import SelmerRank.HigherKramerOddLift
import SelmerRank.HigherKramerDerivativeTrace

/-! At nonsquare separation the two indicated rational classes
remain independent modulo doubles over the ramified field. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddFullChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_full (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r s t : F) (hr : shortRhs W r = 0) (hs : shortRhs W s = 0) (he' : r+s+t = 0)
    (hb : w (s-r) = 1) (hu : w (s-t) < 1) (hst : s ≠ t)
    (hn : ∀ z : F, z^2 ≠ s-r) :
    quadraticNormDimension (finiteUnitsMap v d) h W = 2 := by
  let L := QuadraticField (finiteUnitsMap v d) h
  let i := algebraMap F L
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  let j := finiteExtensionPointMap (L:=L) W
  have hP (a : F) (ha : shortRhs W a = 0) (x y : F) (hxy : W.toAffine.Nonsingular x y)
      (hu : ∀ u : L, u^2 ≠ i (x-a)) (Q : V.toAffine.Point)
      (he : 2 • Q = j (.some _ _ hxy)) : False := by
    have ha' : shortRhs V (i a) = 0 := by
      simpa [shortRhs,V,WeierstrassCurve.baseChange] using congrArg i ha
    have hxy' : V.toAffine.Nonsingular (i x) (i y) :=
      (Affine.baseChange_nonsingular W.toAffine (Algebra.ofId F L).injective _ _).mpr hxy
    obtain ⟨z,hz⟩ := kramer_double_square V _ ha' _ _ hxy' Q he
    rw [←map_sub] at hz
    exact hu z hz
  obtain ⟨x,y,hxy,hx,hx',u,hu',he₁⟩ := kramer_odd_affine v hv W r s t hr hs he' hb hu hn
  have hS : W.toAffine.Nonsingular s 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    simpa [shortRhs] using hs.symm
  apply kramer_double_full v hv d h W (.some x y hxy) (.some s 0 hS)
  · intro Q hQ
    exact hP r hr x y hxy (kramer_odd_lift v d he h _ hx hx') Q hQ
  · intro Q hQ
    exact hP r hr s 0 hS (kramer_odd_lift v d he h _ hb hn) Q hQ
  have hxs : x ≠ s := sub_ne_zero.mp (he₁.trans_ne (mul_ne_zero (pow_ne_zero _ hu') (sub_ne_zero.mpr hst)))
  obtain ⟨hw,hadd⟩ := shortPoint_add_formula W x y s 0 hxy hS hxs
  let m := (y-0)/(x-s)
  let z := m^2-x-s
  have h₁ : (x-s)*(z-s) = 3*s^2+W.a₄ := by
    apply kramer_derivative_product x y s z W.a₄ W.a₆ m hs (shortPoint_equation W x y hxy)
    · unfold z; ring
    · unfold m; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxs),sub_zero]
    exact hxs
  have h₂ : 3*s^2+W.a₄ = (s-r)*(s-t) := by
    have hsr : s ≠ r := sub_ne_zero.mp ((w).ne_zero_iff.mp (hb.trans_ne one_ne_zero))
    have hh : s^2+s*r+r^2+W.a₄ = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hsr)
      rw [mul_zero]
      unfold shortRhs at hr hs
      linear_combination hs - hr
    linear_combination hh + (s-r)*he'
  have h₃ : u^2*(z-s) = s-r := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hst)
    rw [←h₂,←h₁,he₁]
    ring
  intro Q hQ
  rw [hadd] at hQ
  have h₄ : ∀ c : L, c^2 ≠ i (z-s) := by
    intro c hc
    apply kramer_odd_lift v d he h _ hb hn (i u*c)
    rw [mul_pow,←map_pow,hc,←map_mul,h₃]
  exact hP s hs z _ hw h₄ Q hQ

end SelmerRank.HigherRecord

