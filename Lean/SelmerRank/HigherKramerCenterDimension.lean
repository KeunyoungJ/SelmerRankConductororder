import SelmerRank.HigherKramerCompletionCard
import SelmerRank.HigherKramerQuadraticSquare
import SelmerRank.HigherKramerUniqueRoot
import SelmerRank.HigherKramerRationalX
import SelmerRank.HigherKramerDoubleGenerator
import SelmerRank.HigherKramerRootResidual

/-! At additive reduction with odd pair-discriminant order and
even derivative order the midpoint of the pair gives a generator. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerCenterChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_center_dimension (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0) (h₁ : completionOrder v r = 1)
    (hD : ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄)) :
    quadraticNormDimension (finiteUnitsMap v d) h W = 1 := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  let D := -3*r^2-4*W.a₄
  have hD' : ∀ z : L, z^2 ≠ i D := fun z hz => hD (kramer_quadratic_square v d he h D z hz)
  have hn : r ≠ 0 := by
    intro hz
    rw [hz,completionOrder,map_zero,WithZero.log_zero,neg_zero] at h₁
    contradiction
  have hD₀ : D ≠ 0 := by
    intro hz
    apply hD' 0
    rw [hz,map_zero,zero_pow (by decide)]
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
  have h₂ := (localTame_constants v hv).1
  let x := -r/2
  have hx : shortRhs W x = 3*r*D/8 := by
    unfold shortRhs x D
    unfold shortRhs at hr
    linear_combination hr
  have hxo : (2:ℤ) ∣ completionOrder v (shortRhs W x) := by
    rw [hx,completionOrder,map_div₀,show (8:F) = 2^3 by norm_num,map_pow,h₂,one_pow,div_one,
      map_mul,map_mul,h₃,one_mul,WithZero.log_mul ((w).ne_zero_iff.mpr hn) ((w).ne_zero_iff.mpr hD₀)]
    change ¬ (2:ℤ) ∣ -(w D).log at hD
    unfold completionOrder at h₁
    omega
  have hx' : ¬ (2:ℤ) ∣ completionOrder v (x-r) := by
    rw [show x-r = -(3*r)/2 by unfold x; ring,completionOrder,map_div₀,h₂,div_one,
      (w).map_neg,map_mul,h₃,one_mul]
    unfold completionOrder at h₁
    omega
  have hy : ∃ y : L, y^2 = i (shortRhs W x) := by
    have hne : shortRhs W x ≠ 0 := by
      rw [hx]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn) hD₀) (by norm_num)
    rcases kramer_pair_square_class v hv d he h _ hne hxo with ⟨y,hy⟩|⟨y,_,hy⟩
    · exact ⟨i y,by rw [←map_pow,hy]⟩
    · exact ⟨quadraticRoot a h * i y,by rw [mul_pow,quadraticRoot_sq,←map_pow,←map_mul,←hy]⟩
  obtain ⟨y,hy⟩ := hy
  have hxy : V.toAffine.Nonsingular (i x) y := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero V.Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    simpa [shortRhs,V,WeierstrassCurve.baseChange] using hy
  have hV : shortRhs V (i r) = 0 := by
    simpa [shortRhs,V,WeierstrassCurve.baseChange] using congrArg i hr
  have hVL : ∀ z : L, z^2 ≠ -3*(i r)^2-4*V.a₄ := by
    simpa [D,V,WeierstrassCurve.baseChange,map_ofNat] using hD'
  have hF : ∀ z : F, z^2 ≠ D := fun z hz => hD' (i z) (by rw [←map_pow,hz])
  apply kramer_double_generator v hv a h W (.some (i x) y hxy)
  · intro X hX
    obtain ⟨z,hz⟩ := kramer_double_square V _ hV _ _ hxy X hX
    rw [←map_sub] at hz
    exact hx' (kramer_quadratic_square v d he h _ z hz)
  · exact kramer_rational_x a h W x y hxy
  · exact (kramer_completion_card v hv d h W).trans
      (kramer_unique_root_card V V.Δ'.ne_zero _ hV hVL)
  · exact kramer_unique_root_card W W.Δ'.ne_zero _ hr hF

end SelmerRank.HigherRecord

