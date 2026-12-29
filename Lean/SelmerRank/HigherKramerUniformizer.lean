import SelmerRank.HigherKramerTwistConductor
import SelmerRank.HigherKramerRamifiedBit

/-! A single ramified square class at each tame place suffices for
the twist sign of every good model. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def UniformizerGoodSign : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v), (6:𝓞 K) ∉ v.asIdeal →
    localValuation v (localEquation v p).Δ = 1 →
    R.bit v (localTwistEquation v (globalUniformizer v) p) =
      normBit (finiteUnitsMap v (globalUniformizer v)) (-1)

theorem kramer_uniformizer_bit (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (h : ¬ (2:ℤ) ∣ ordPrime K v d) :
    normBit (finiteUnitsMap v d) (-1) = normBit (finiteUnitsMap v (globalUniformizer v)) (-1) := by
  have h₁ (e : Kˣ) (he : ¬ (2:ℤ) ∣ ordPrime K v e) :
      (-1 : (LocalField v)ˣ) ∈ quadraticNorms (finiteUnitsMap v e) ↔
        IsSquare (IsLocalRing.residue (LocalIntegers v) (-1)) := by
    have hu : localValuation v ((-1 : (LocalField v)ˣ).val) = 1 := by simp
    have hs := hilbert_odd_unit v e he (-1) hu
    have h' := hilbert_unit_square v hv (-1) hu
    exact ⟨hs,fun ha => h' ha _⟩
  rw [normBit,normBit,h₁ d h,h₁ _ (by rw [globalUniformizer_order]; decide)]

theorem kramer_uniformizer_sign (hR : LocalBadSignStability R) :
    TameRamifiedTwistSign R ↔ UniformizerGoodSign R := by
  constructor
  · intro H v p hv hg
    exact H v _ (by rw [globalUniformizer_order]; decide) p hv hg
  · intro H v d h p hv hg
    let π := globalUniformizer v
    let e := d / π
    have he : (2:ℤ) ∣ ordPrime K v e := by
      have hq := ordPrime_mul v e π
      rw [show e*π = d from div_mul_cancel _ _,show ordPrime K v π = 1 from globalUniformizer_order v] at hq
      omega
    have hd : (localEquation v p).Δ ≠ 0 := by
      intro hz
      rw [hz,map_zero] at hg
      exact zero_ne_one hg
    let x := (finiteUnitsMap v π).val^2 * (p.1:LocalField v)
    let y := (finiteUnitsMap v π).val^3 * (p.2:LocalField v)
    have ht : (localShort x y).Δ ≠ 0 := by
      have hh : (localShort x y).Δ = (finiteUnitsMap v π).val^6 * (localEquation v p).Δ := by
        simp [localShort,x,y,localEquation,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
          WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
        ring
      rw [hh]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
    have hs := kramer_root_unramified v R hR e hv he x y ht
    have he' : localShortTwist x y (finiteUnitsMap v e) = localTwistEquation v d p := by
      have h₁ : d = e*π := (div_mul_cancel _ _).symm
      rw [h₁]
      ext1 <;> simp [localShortTwist,localShort,localTwistEquation,x,y,finiteUnitsMap,mul_pow] <;> ring
    have h₂ : localShort x y = localTwistEquation v π p := rfl
    rw [he',h₂,kramer_uniformizer_exponent v hC (residueCharacteristic_tame v hv) p hg,
      show ((2:ℕ):ZMod 2) = 0 by decide,zero_mul] at hs
    rw [kramer_uniformizer_bit v hv d h,←H v p hv hg]
    exact (add_eq_zero_iff_eq_neg.mp hs).trans (neg_eq_iff_add_eq_zero.mpr (bit_add_self _))

end SelmerRank.HigherRecord

