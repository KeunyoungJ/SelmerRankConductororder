import SelmerRank.HigherKramerOddUnit
import SelmerRank.HigherKramerHalfFactors
import SelmerRank.HigherKramerHalfExplicit
import SelmerRank.HigherHilbertExtension

/-! Divisibility over the ramified quadratic field when the remaining
pair of roots does not split there. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerOddHalfChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_half_iff (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0)
    (hn : ∀ z : QuadraticField (finiteUnitsMap v d) h, z^2 ≠ algebraMap F _ (-3*r^2-4*W.a₄))
    (x : F) (y : QuadraticField (finiteUnitsMap v d) h)
    (hxy : (W⁄(QuadraticField (finiteUnitsMap v d) h)).toAffine.Nonsingular (algebraMap F _ x) y) :
    (∃ P, 2 • P = Affine.Point.some _ _ hxy) ↔
    (∃ s : QuadraticField (finiteUnitsMap v d) h, s^2 = algebraMap F _ (x-r)) ∧
      ∃ t : F, t^2 = x^2+x*r+r^2+W.a₄ := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  have hV : shortRhs V (i r) = 0 := by
    simpa [shortRhs,V,WeierstrassCurve.baseChange] using congrArg i hr
  let q := x^2+x*r+r^2+W.a₄
  have hq : i q = (i x)^2+i x*i r+(i r)^2+V.a₄ := by
    simp [q,V,WeierstrassCurve.baseChange]
    rfl
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨by rw [map_sub]; exact kramer_double_square V _ hV _ _ hxy P hP, ?_⟩
    obtain ⟨t,m,ht,hm⟩ := kramer_half_factors V _ hV _ _ hxy P hP
    rw [←hq] at ht
    obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
    have hs : (σ t)^2 = t^2 := by rw [←map_pow,ht,σ.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs|hs
    · obtain ⟨b,hb⟩ := hilbert_fixed_field a h σ hσ t hs
      exact ⟨b,i.injective (by rw [map_pow,hb,ht])⟩
    exfalso
    apply hn (m*σ m)
    rw [mul_pow,←map_pow,hm,map_add,map_add,map_mul,map_mul,map_ofNat,σ.commutes,σ.commutes,hs,
      map_sub,map_mul,map_pow,map_mul,map_neg,map_ofNat,map_ofNat]
    change _ = -3*(i r)^2-4*V.a₄
    rw [hq] at ht
    linear_combination -4*ht
  · rintro ⟨⟨s,hs⟩,t,ht⟩
    have hprod : (2*x+r+2*t)*(2*x+r-2*t) = -3*r^2-4*W.a₄ := by
      linear_combination -4*ht
    have hM : ∃ b : F, b^2 = q ∧ ∃ m : L, m^2 = i (2*x+r+2*b) := by
      rcases kramer_odd_pair_square v hv d he h (2*x+r+2*t) (2*x+r-2*t) (hprod ▸ hn) with h₁|h₁
      · exact ⟨t,ht,h₁⟩
      · exact ⟨-t,by rw [neg_sq]; exact ht,by rw [mul_neg,←sub_eq_add_neg]; exact h₁⟩
    obtain ⟨b,hb,m,hm⟩ := hM
    have hy : y^2 = i ((x-r)*q) := by
      rw [shortPoint_equation V _ _ hxy]
      have hx : shortRhs W x = (x-r)*q := by
        unfold shortRhs q at *
        linear_combination hr
      rw [←hx]
      simp [shortRhs,V,WeierstrassCurve.baseChange]
      rfl
    have ht' : (i b)^2 = (i x)^2+i x*i r+(i r)^2+V.a₄ := by rw [←map_pow,hb,hq]
    rw [map_sub] at hs
    rw [map_add,map_add,map_mul,map_mul,map_ofNat] at hm
    have h₁ : (s*i b)^2 = y^2 := by rw [mul_pow,hs,←map_pow,hb,hy,map_mul,map_sub]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁ with hl|hl
    · exact kramer_half_explicit V _ _ _ hxy (-s) _ m (by rw [neg_sq,hs]) ht'
        (by rw [neg_mul,hl]) hm
    · exact kramer_half_explicit V _ _ _ hxy s _ m hs ht' hl hm

end SelmerRank.HigherRecord

