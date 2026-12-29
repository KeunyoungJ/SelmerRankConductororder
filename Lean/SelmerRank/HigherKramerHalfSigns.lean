import SelmerRank.HigherKramerRamifiedSigns
import SelmerRank.HigherKramerOddCriterion

/-! The remaining norm computation is needed only when the close pair
splits over the ramified extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def TameHalfSign : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ) (r : LocalField v),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      TameRamifiedDatum hC v p a r →
      ¬ ((∀ z : LocalField v, z^2 ≠ -3*r^2-4*(p.1:LocalField v)) ∧
        (∀ z : LocalField v, z^2 ≠ 3*r^2+(p.1:LocalField v))) →
      ¬ (localValuation v (3*r^2+(p.1:LocalField v)) = 1 ∧
        localValuation v (-3*r^2-4*(p.1:LocalField v)) < 1 ∧
        (∃ z : LocalField v, z^2 = -3*r^2-4*(p.1:LocalField v))) →
      (∀ z : QuadraticField (finiteUnitsMap v a) h,
        z^2 ≠ algebraMap (LocalField v) _ (-3*r^2-4*(p.1:LocalField v))) →
      (if TameHalfCondition v a h (localEquation v p) r then (0:ZMod 2) else 1) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

def TameSplitResidual : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ) (r : LocalField v),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      TameRamifiedDatum hC v p a r →
      ¬ ((∀ z : LocalField v, z^2 ≠ -3*r^2-4*(p.1:LocalField v)) ∧
        (∀ z : LocalField v, z^2 ≠ 3*r^2+(p.1:LocalField v))) →
      ¬ (localValuation v (3*r^2+(p.1:LocalField v)) = 1 ∧
        localValuation v (-3*r^2-4*(p.1:LocalField v)) < 1 ∧
        (∃ z : LocalField v, z^2 = -3*r^2-4*(p.1:LocalField v))) →
      (∃ z : QuadraticField (finiteUnitsMap v a) h,
        z^2 = algebraMap (LocalField v) _ (-3*r^2-4*(p.1:LocalField v))) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

theorem kramer_half_signs (hL : TameHalfSign R) (hR : TameSplitResidual R) :
    TameRemainingPair R := by
  intro v p a
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro r h hd h₁ h₂
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd.1)
  by_cases hn : ∃ z : QuadraticField (finiteUnitsMap v a) h,
      z^2 = algebraMap F _ (-3*r^2-4*(p.1:F))
  · exact hR v p a r h hd h₁ h₂ hn
  push Not at hn
  rw [kramer_odd_criterion v (kramer_tame_six v hd.2.2.2.1) a hd.2.2.1 h (localEquation v p)
    r hd.2.2.2.2.2.1 hn, ←hL v p a r h hd h₁ h₂ hn]
  split <;> decide

end SelmerRank.HigherRecord

