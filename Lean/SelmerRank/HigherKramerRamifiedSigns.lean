import SelmerRank.HigherKramerRamifiedResidual
import SelmerRank.HigherKramerRamifiedPair
import SelmerRank.HigherKramerRamifiedSplit

/-! Explicit sign comparisons in the two additional tame ramified
cases with a rational cubic root. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def TameRamifiedDatum (hC : LocalConductorInput K) (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (a : Kˣ) (r : LocalField v) : Prop :=
  (localEquation v p).Δ ≠ 0 ∧ localPrimitive v p ∧ ordPrime K v a = 1 ∧
  5 ≤ residueCharacteristic v ∧ localConductorExponent v hC (localEquation v p) ≠ 0 ∧
  shortRhs (localEquation v p) r = 0 ∧
  ¬ (p.1 ∈ localResidueIdeal v 2 ∧ p.2 ∈ localResidueIdeal v 3 ∧
    localValuation v (localEquation v p).Δ = residueThreshold 6)

def TamePairSign : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ) (r : LocalField v),
    TameRamifiedDatum hC v p a r →
    (∀ z : LocalField v, z^2 ≠ -3*r^2-4*(p.1:LocalField v)) →
    (∀ z : LocalField v, z^2 ≠ 3*r^2+(p.1:LocalField v)) →
    (if ∃ z : LocalField v, -3*r^2-4*(p.1:LocalField v) = (finiteUnitsMap v a).val*z^2
      then (0:ZMod 2) else 1) =
      R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
        normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

def TameSplitSign : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ) (r : LocalField v),
    TameRamifiedDatum hC v p a r →
    localValuation v (3*r^2+(p.1:LocalField v)) = 1 →
    localValuation v (-3*r^2-4*(p.1:LocalField v)) < 1 →
    (∃ z : LocalField v, z^2 = -3*r^2-4*(p.1:LocalField v)) →
    (if ∃ z : LocalField v, z^2 = -(3*r/2) then (1:ZMod 2) else 0) =
      R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
        normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

def TameRemainingPair : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ) (r : LocalField v),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      TameRamifiedDatum hC v p a r →
      ¬ ((∀ z : LocalField v, z^2 ≠ -3*r^2-4*(p.1:LocalField v)) ∧
        (∀ z : LocalField v, z^2 ≠ 3*r^2+(p.1:LocalField v))) →
      ¬ (localValuation v (3*r^2+(p.1:LocalField v)) = 1 ∧
        localValuation v (-3*r^2-4*(p.1:LocalField v)) < 1 ∧
        (∃ z : LocalField v, z^2 = -3*r^2-4*(p.1:LocalField v))) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

theorem kramer_ramified_signs (hA : TamePairSign R) (hB : TameSplitSign R)
    (hR : TameRemainingPair R) : TameRamifiedRoot R := by
  intro v p a
  let F := LocalField v
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp he hv hc
  rintro ⟨r,hr⟩ hg
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  have hD : TameRamifiedDatum hC v p a r := ⟨hd,hp,he,hv,hc,hr,hg⟩
  have hv' := kramer_tame_six v hv
  by_cases h₁ : (∀ z : F, z^2 ≠ -3*r^2-4*(p.1:F)) ∧ (∀ z : F, z^2 ≠ 3*r^2+(p.1:F))
  · have hh := kramer_nonsquare_pair v hv' a h W r hr h₁.1 h₁.2
    dsimp only at hh
    by_cases hu : ∃ t : F, -3*r^2-4*W.a₄ = (finiteUnitsMap v a).val*t^2
    · rw [ite_eq_left hu] at hh
      rw [show quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) = 0 from hh,
        ←hA v p a r hD h₁.1 h₁.2,ite_eq_left (show ∃ t : F, -3*r^2-4*(p.1:F) = (finiteUnitsMap v a).val*t^2 from hu)]
      decide
    · rw [ite_eq_right hu] at hh
      rw [show quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) = 1 from hh,
        ←hA v p a r hD h₁.1 h₁.2,ite_eq_right (show ¬ ∃ t : F, -3*r^2-4*(p.1:F) = (finiteUnitsMap v a).val*t^2 from hu)]
      decide
  by_cases h₂ : localValuation v (3*r^2+(p.1:F)) = 1 ∧
      localValuation v (-3*r^2-4*(p.1:F)) < 1 ∧ (∃ z : F, z^2 = -3*r^2-4*(p.1:F))
  · obtain ⟨h₃,h₄,z,hz⟩ := h₂
    have hh := kramer_ramified_split v hv' a he h W r hr h₃ h₄ z hz
    change quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) =
      if ∃ t : F, t^2 = -(3*r/2) then 1 else 2 at hh
    rw [hh,←hB v p a r hD h₃ h₄ ⟨z,hz⟩]
    split <;> decide
  exact hR v p a r h hD h₁ h₂

end SelmerRank.HigherRecord

