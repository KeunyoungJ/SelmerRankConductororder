import SelmerRank.HigherKramerOddHalf
import SelmerRank.HigherKramerRationalX
import SelmerRank.HigherKramerDoubleGenerator
import SelmerRank.HigherKramerCompletionCard
import SelmerRank.HigherKramerUniqueRoot
import SelmerRank.HigherKramerNormGenerator

/-! The norm index for a nonsplit remaining pair is detected by
the existence of an indivisible point with rational abscissa. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddCriterionChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

def TameHalfCondition (d : Kˣ) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) (r : F) : Prop :=
  ∀ x : F, (∃ y : QuadraticField (finiteUnitsMap v d) h, y^2 = algebraMap F _ (shortRhs W x)) →
    (∃ s : QuadraticField (finiteUnitsMap v d) h, s^2 = algebraMap F _ (x-r)) ∧
    ∃ t : F, t^2 = x^2+x*r+r^2+W.a₄

theorem kramer_odd_criterion (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0)
    (hD : ∀ z : QuadraticField (finiteUnitsMap v d) h, z^2 ≠ algebraMap F _ (-3*r^2-4*W.a₄)) :
    quadraticNormDimension (finiteUnitsMap v d) h W = if TameHalfCondition v d h W r then 0 else 1 := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  let D := -3*r^2-4*W.a₄
  have hF : ∀ z : F, z^2 ≠ D := fun z hz => hD (i z) (by rw [←map_pow,hz])
  have hV : shortRhs V (i r) = 0 := by
    simpa [shortRhs,V,WeierstrassCurve.baseChange] using congrArg i hr
  have hVL : ∀ z : L, z^2 ≠ -3*(i r)^2-4*V.a₄ := by
    intro z hz
    apply hD z
    rw [map_sub,map_mul,map_neg,map_ofNat,map_pow,map_mul,map_ofNat]
    exact hz
  have hcard := (kramer_completion_card v hv d h W).trans
    (kramer_unique_root_card V V.Δ'.ne_zero _ hV hVL)
  by_cases hT : TameHalfCondition v d h W r
  case neg =>
    rw [ite_eq_right hT]
    unfold TameHalfCondition at hT
    push Not at hT
    obtain ⟨x,⟨y,hy⟩,hf⟩ := hT
    have hxy : V.toAffine.Nonsingular (i x) y := by
      apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero V.Δ'.ne_zero).mp
      rw [Affine.equation_iff]
      rw [hy]
      simp [shortRhs,V,WeierstrassCurve.baseChange]
      rfl
    apply kramer_double_generator v hv a h W (.some _ _ hxy) _
      (kramer_rational_x a h W x y hxy) hcard (kramer_unique_root_card W W.Δ'.ne_zero r hr hF)
    intro P hp
    obtain ⟨hs,t,ht⟩ := (kramer_odd_half_iff v hv d he h W r hr hD x y hxy).mp ⟨P,hp⟩
    exact hf hs t ht
  rw [ite_eq_left hT]
  have hn : ∃ P : V.toAffine.Point, ∀ Q, 2 • Q ≠ P := by
    by_contra! e
    let : Unique (DivisionQuotient V.toAffine.Point 2) := ⟨⟨0⟩,fun z => by
      induction z using QuotientAddGroup.induction_on with
      | _ X => exact (QuotientAddGroup.eq_zero_iff _).mpr (e X)⟩
    rw [Nat.card_unique] at hcard
    contradiction
  obtain ⟨P,hP⟩ := hn
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
  let g := finiteExtensionGaloisMap W σ
  let j := finiteExtensionPointMap («L»:=L) W
  have hdiv (T : V.toAffine.Point) (ht : g T = T ∨ g T = -T) : ∃ Q, 2 • Q = T := by
    cases T with
    | zero => exact ⟨0,nsmul_zero _⟩
    | some x y hxy =>
      have hx : σ x = x := by
        rcases ht with hT|hT
        · exact (Affine.Point.some.inj hT).1
        · rw [Affine.Point.neg_some] at hT
          exact (Affine.Point.some.inj hT).1
      obtain ⟨z,hz⟩ := hilbert_fixed_field a h σ hσ x hx
      subst x
      apply (kramer_odd_half_iff v hv d he h W r hr hD z y hxy).mpr
      refine hT z ⟨y,?_⟩
      rw [shortPoint_equation V _ _ hxy]
      simp [shortRhs,V,WeierstrassCurve.baseChange]
      rfl
  apply kramer_norm_generator v hv a h W (kramer_unique_root_card W W.Δ'.ne_zero r hr hF) P
  intro B hB
  have h₁ : g (j B) = j B := (finiteExtensionPointMap_fixed W _).mp ⟨B,rfl⟩ σ
  have h₂ : P + g P = 2 • j B := by
    rw [←map_nsmul,hB,ellipticNorm_map,quadratic_trace_pair W σ hσ (quadraticField_finrank a h)]
  obtain ⟨Q,hQ⟩ := hdiv (j B) (Or.inl h₁)
  obtain ⟨R,hR⟩ := hdiv (P-j B) (Or.inr (by
    rw [map_sub,h₁]
    rw [two_nsmul] at h₂
    rw [show g P = j B+j B-P by rw [←h₂]; abel]
    abel))
  apply hP (R+Q)
  rw [two_nsmul] at hR hQ ⊢
  calc
    R+Q+(R+Q) = (R+R)+(Q+Q) := by abel
    _ = P := by rw [hR,hQ,sub_add_cancel]

end SelmerRank.HigherRecord


