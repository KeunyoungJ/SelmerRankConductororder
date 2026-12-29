import SelmerRank.HigherKramerOddTangentFactors
import SelmerRank.HigherKramerHalfExplicit
import SelmerRank.HigherKramerQuadraticSquare
import SelmerRank.HigherKramerOddPairClass

/-! When the close pair has odd discriminant order, every point
over the unramified quadratic field with rational abscissa is divisible by two. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddHalfXChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_half_rational_x (hv : (2:LocalResidue v) ≠ 0)
    (d : Kˣ) (he : ordPrime K v d = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0) (hc : (2:ℤ) ∣ completionOrder v (3*r))
    (hd : w (-3*r^2-4*W.a₄) < w (3*r)^2) (ho : ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄))
    (x : F) (y : QuadraticField (finiteUnitsMap v d) h)
    (hxy : (W⁄(QuadraticField (finiteUnitsMap v d) h)).toAffine.Nonsingular (algebraMap F _ x) y) :
    ∃ Q, 2 • Q = Affine.Point.some _ _ hxy := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  have hy : y^2 = i ((x-r)*(x^2+x*r+r^2+W.a₄)) := by
    rw [shortPoint_equation V _ _ hxy]
    have hx : shortRhs W x = (x-r)*(x^2+x*r+r^2+W.a₄) := by
      unfold shortRhs at hr ⊢
      linear_combination hr
    rw [←hx]
    simp [shortRhs,V,WeierstrassCurve.baseChange]
    rfl
  obtain ⟨t,ht,ht',hm,hm'⟩ := kramer_odd_tangent_factors v hv r W.a₄ x hc hd ho
    (kramer_quadratic_square v d he h _ y hy)
  have hM : ∃ m : L, m^2 = i (2*x+r+2*t) := by
    rcases kramer_odd_pair_class v hv d he h _ hm hm' with ⟨m,hm₁⟩|⟨m,_,hm₁⟩
    · exact ⟨i m,by rw [←map_pow,hm₁]⟩
    · exact ⟨quadraticRoot a h * i m,by rw [mul_pow,quadraticRoot_sq,←map_pow,←map_mul,←hm₁]⟩
  obtain ⟨m,hm₁⟩ := hM
  have ht₀ : i t ≠ 0 := (map_ne_zero i).mpr ht
  have hs : (-y/i t)^2 = i x-i r := by
    rw [div_pow,neg_sq,hy,←map_pow,ht',←map_sub,←map_div₀,mul_div_cancel_right₀ _
      (ht' ▸ pow_ne_zero _ ht)]
  apply kramer_half_explicit V (i r) _ _ hxy (-y/i t) (i t) m hs
  · rw [←map_pow,ht',map_add,map_add,map_add,map_pow,map_mul,map_pow]
    rfl
  · exact div_mul_cancel₀ _ ht₀
  · rw [hm₁,map_add,map_add,map_mul,map_mul,map_ofNat]

end SelmerRank.HigherRecord


