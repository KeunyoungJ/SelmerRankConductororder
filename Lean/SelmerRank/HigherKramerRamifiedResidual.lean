import SelmerRank.HigherKramerGoodDescent
import SelmerRank.HigherKramerRootDimension

/-! Isolate the wild cases and the remaining tame ramified conditions.
The no-root case only needs a sign comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def KramerWildPrimitive : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p →
      (ordPrime K v a = 0 ∨ ordPrime K v a = 1) → residueCharacteristic v < 5 →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

def TameNoRootSign : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    (localEquation v p).Δ ≠ 0 → localPrimitive v p → ordPrime K v a = 1 →
    5 ≤ residueCharacteristic v → localConductorExponent v hC (localEquation v p) ≠ 0 →
    (∀ x : LocalField v, x^3+(p.1:LocalField v)*x+(p.2:LocalField v) ≠ 0) →
    R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) =
      normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

def TameRamifiedRoot : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p → ordPrime K v a = 1 →
      5 ≤ residueCharacteristic v → localConductorExponent v hC (localEquation v p) ≠ 0 →
      (∃ x : LocalField v, x^3+(p.1:LocalField v)*x+(p.2:LocalField v) = 0) →
      ¬ (p.1 ∈ localResidueIdeal v 2 ∧ p.2 ∈ localResidueIdeal v 3 ∧
        localValuation v (localEquation v p).Δ = residueThreshold 6) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

theorem kramer_ramified_residual (hW : KramerWildPrimitive R)
    (hG : TameRamifiedTwistSign R) (hN : TameNoRootSign R) (hT : TameRamifiedRoot R) :
    KramerWildOrRamified R := by
  intro v p a
  let F := LocalField v
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp he hv
  by_cases hw : residueCharacteristic v < 5
  · exact hW v p a h hd hp he hw
  obtain ⟨ha,hc⟩ := hv.resolve_left hw
  have hv' := kramer_tame_six v (not_lt.mp hw)
  by_cases hg : p.1 ∈ localResidueIdeal v 2 ∧ p.2 ∈ localResidueIdeal v 3 ∧
      localValuation v (localEquation v p).Δ = residueThreshold 6
  · obtain ⟨q,hq,hq'⟩ := kramer_good_descent v a ha p hg.1 hg.2.1 hg.2.2
    have ht := kramer_good_twist_formula v R hG hv' a ha h q hq (hq'.symm ▸ hd)
    have ht' : (localTwistEquation v a p).Δ ≠ 0 := by
      have h₁ : (localTwistEquation v a p).Δ = (finiteUnitsMap v a).val^6 * (localEquation v p).Δ := by
        simp [localTwistEquation,localEquation,finiteUnitsMap,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
          WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
        ring
      rw [h₁]
      exact mul_ne_zero (pow_ne_zero _ (finiteUnitsMap v a).ne_zero) hd
    let C : VariableChange F := ⟨finiteUnitsMap v a,0,0,0⟩
    have hC' : C • localTwistEquation v a p = localEquation v q := by
      have h₁ := congrArg WeierstrassCurve.a₄ hq'
      have h₂ := congrArg WeierstrassCurve.a₆ hq'
      change (finiteUnitsMap v a).val^2*(q.1:F) = (p.1:F) at h₁
      change (finiteUnitsMap v a).val^3*(q.2:F) = (p.2:F) at h₂
      ext1
      · simp [C,localTwistEquation,localEquation,variableChange_a₁]
      · simp [C,localTwistEquation,localEquation,variableChange_a₂]
      · simp [C,localTwistEquation,localEquation,variableChange_a₃]
      · simp [C,localTwistEquation,localEquation,variableChange_a₄,finiteUnitsMap]
        rw [←h₁]
        field_simp
        rfl
      · simp [C,localTwistEquation,localEquation,variableChange_a₆,finiteUnitsMap]
        rw [←h₂]
        field_simp
        rfl
    rw [←R.change v _ C ht',hC',localDiscUnit,dite_eq_left hd]
    simpa only [hq'] using ht
  by_cases hr : ∃ x : F, x^3+(p.1:F)*x+(p.2:F) = 0
  · exact hT v p a h hd hp ha (not_lt.mp hw) hc hr hg
  push Not at hr
  have he' := kramer_nonroot_norm v _ h _ _ hd hr hv'
  rw [show quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) = 0 from he',
    hN v p a hd hp ha (not_lt.mp hw) hc hr,bit_add_self,Nat.cast_zero]

end SelmerRank.HigherRecord

