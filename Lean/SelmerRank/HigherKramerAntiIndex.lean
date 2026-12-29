import SelmerRank.HigherKramerAntiSum
import SelmerRank.HigherKramerUnitTranslate
import SelmerRank.HigherKramerPairTracePoint
import SelmerRank.HigherKramerDoubleSpan
import SelmerRank.HigherKramerPairIndex
import SelmerRank.HigherKramerRationalX

/-! With a conjugate pair and unit separation from the rational root,
the norm index is detected by divisibility of the rational two-torsion. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerAntiIndexChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_anti_index (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r t : F) (hr : shortRhs W r = 0) (hr' : W.toAffine.Nonsingular r 0)
    (ht : t ≠ 0) (hD : -3*r^2-4*W.a₄ = (finiteUnitsMap v d).val*t^2)
    (hb : w (-(3*r/2)) = 1) (hu : w ((finiteUnitsMap v d).val*t^2) < 1) :
    quadraticNormDimension (finiteUnitsMap v d) h W =
      if ∃ P, 2 • P = Affine.Point.some _ _ hr' then 1 else 0 := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  split
  case isFalse hn =>
    push Not at hn
    exact kramer_pair_index v hv a h W r hr hr' t ht hD hn
  case isTrue hs =>
    obtain ⟨u,hu',hu''⟩ := kramer_unit_translate v hv _ hb
    let x := r+u^2
    have hx : x+r/2 = u^2-(-(3*r/2)) := by unfold x; ring
    rw [←hx] at hu' hu''
    obtain ⟨b,hb'⟩ := kramer_square_perturb v hv (x+r/2) (a.val*t^2/4) (by
      rw [map_div₀,(localTame_constants v hv).2.1,div_one,hu',one_pow]
      exact hu)
    have hxy : W.toAffine.Nonsingular x (u*b) := by
      apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero).mp
      rw [Affine.equation_iff]
      simp
      change (u*b)^2 = shortRhs W x
      rw [mul_pow,hb',←hD]
      unfold shortRhs at hr ⊢
      unfold x
      linear_combination -hr
    have hxy' : V.toAffine.Nonsingular (i x) (i (u*b)) :=
      (Affine.baseChange_nonsingular W.toAffine (Algebra.ofId F L).injective _ _).mpr hxy
    obtain ⟨s,hS,he',hN⟩ := kramer_pair_trace_point a h W r hr hr' t ht hD
    obtain ⟨h₁,h₂,h₃⟩ := kramer_anti_sum v hv d he h W r t ht hD hb hu x _ hu' hu'' hxy' s he' hS
    apply kramer_double_span v hv d h W _ _ h₁ h₂ h₃ (kramer_rational_x a h W x _ hxy')
    · rw [hN]
      obtain ⟨P,hP⟩ := hs
      exact ⟨P,hP.symm⟩
    apply kramer_unique_root_card W W.Δ'.ne_zero r hr
    intro z hz
    apply h (z/t)
    rw [div_pow,hz,hD,mul_div_cancel_right₀ _ (pow_ne_zero _ ht)]

end SelmerRank.HigherRecord

