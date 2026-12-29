import SelmerRank.HigherKramerUnit
import SelmerRank.HigherKramerRemainingGoals
import SelmerRank.HigherHilbertLocalPair

/-! Good short equations of arbitrary scale and nonsplit quadratic
parameters of arbitrary even valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerNormalizeChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_twist_normalize (x y : F) (d u t e : Fˣ)
    (h : d = t^2 * e) (p : A × A)
    (hp : (⟨u,0,0,0⟩ : VariableChange F) • localShort x y = localEquation v p) :
    (⟨u*t,0,0,0⟩ : VariableChange F) • localShortTwist x y d = localShortTwist (p.1:F) (p.2:F) e := by
  have h₄ : (u⁻¹:Fˣ).val^4 * x = (p.1:F) := by
    have he := congrArg WeierstrassCurve.a₄ hp
    simpa [variableChange_a₄,localShort,localEquation] using he
  have h₆ : (u⁻¹:Fˣ).val^6 * y = (p.2:F) := by
    have he := congrArg WeierstrassCurve.a₆ hp
    simpa [variableChange_a₆,localShort,localEquation] using he
  rw [h]
  ext1
  · simp [localShortTwist,localShort,variableChange_a₁]
  · simp [localShortTwist,localShort,variableChange_a₂]
  · simp [localShortTwist,localShort,variableChange_a₃]
  · rw [←h₄]
    simp [localShortTwist,localShort,variableChange_a₄]
    field_simp
  · rw [←h₆]
    simp [localShortTwist,localShort,variableChange_a₆]
    field_simp

variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

theorem kramer_even_good (hv : (6:𝓞 K) ∉ v.asIdeal) (x y : F) (d u : Fˣ)
    (h : ∀ z : F, z^2 ≠ d.val) (hd : (localShort x y).Δ ≠ 0)
    (he : (2:ℤ) ∣ (w d.val).log) (p : A × A)
    (hp : (⟨u,0,0,0⟩ : VariableChange F) • localShort x y = localEquation v p)
    (hg : w (localEquation v p).Δ = 1) :
    (quadraticNormDimension d h (localShort x y) : ZMod 2) =
      R.bit v (localShortTwist x y d) + R.bit v (localShort x y) +
        normBit d (-1 * Units.mk0 _ hd) := by
  let W := localShort x y
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  let C : VariableChange F := ⟨u,0,0,0⟩
  have hN : Function.Surjective (ellipticNorm (L:=QuadraticField d h) (C • W)) := by
    change Function.Surjective (ellipticNorm (L:=QuadraticField d h)
      ((⟨u,0,0,0⟩ : VariableChange F) • localShort x y))
    rw [hp]
    exact kramer_norm_even v hv d h he p hg
  have h₁ := kramer_norm_zero v d h W (kramer_norm_surjective_change W C hN)
  have h₂ := R.change v _ (⟨u,0,0,0⟩ : VariableChange F) hd
  rw [hp,kramer_unit_root v R _ (localEquation_integral v p) hg] at h₂
  obtain ⟨t,e,ht,hu,_⟩ := kramer_unit_parameter v hv d h he
  have hT : (localShortTwist x y d).Δ ≠ 0 := by
    have h' : (localShortTwist x y d).Δ = d.val^6 * (localShort x y).Δ := by
      simp [localShortTwist,localShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
        WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
      ring
    rw [h']
    exact mul_ne_zero (pow_ne_zero _ d.ne_zero) hd
  have h₃ := R.change v _ (⟨u*t,0,0,0⟩ : VariableChange F) hT
  rw [kramer_twist_normalize v x y d u t e ht p hp,kramer_unit_twist v R e hu p hg] at h₃
  have h₄ : normBit d (-1 * Units.mk0 _ hd) = 0 := by
    let z := u⁻¹^12 * (-1 * Units.mk0 _ hd)
    have hz : w z.val = 1 := by
      rw [←hp,variableChange_Δ,map_mul,map_pow] at hg
      unfold z
      rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mul,Units.val_neg,
        Units.val_one,Units.val_mk0,neg_mul,one_mul,map_mul,map_pow,(w).map_neg]
      exact hg
    have hb := kramer_even_unit_bit v hv d h he z hz
    unfold z at hb
    rw [normBit_mul _ (local_norm_index_dvd v d),normBit_pow_even d u⁻¹ 6,zero_add] at hb
    exact hb
  rw [←h₂,←h₃,h₄]
  change (quadraticNormDimension d h W : ZMod 2) = 0 + 0 + 0
  rw [h₁]
  simp

end SelmerRank.HigherRecord

