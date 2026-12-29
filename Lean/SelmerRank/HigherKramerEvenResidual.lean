import SelmerRank.HigherKramerSimpleResidual
import SelmerRank.HigherKramerOddPairNorm

/-! The residual norm obligation at multiplicative reduction is the case of even pair order. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def TameEvenResidual (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (v : FinitePrime K) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (6:𝓞 K) ∉ v.asIdeal → ordPrime K v a = 0 →
      ∀ (W : WeierstrassCurve (LocalField v)) [W.IsShortNF] [W.IsElliptic]
        (r : LocalField v), shortRhs W r = 0 →
      localValuation v (3*r^2+W.a₄) = 1 →
      localValuation v (-3*r^2-4*W.a₄) < 1 →
      (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄) →
      quadraticNormDimension (finiteUnitsMap v a) h W = 1

theorem kramer_even_residual (H : TameEvenResidual K) : TameSimpleResidual K := by
  intro v a
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hv he W hW hW' r hr hc hd
  let D := -3*r^2-4*W.a₄
  by_cases ho : (2:ℤ) ∣ completionOrder v D
  · have h₁ := H v a h hv he W r hr hc hd ho
    rw [h₁,show (completionOrder v D : ZMod 2) = 0 from
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ho]
    decide
  have h₁ := kramer_odd_pair_norm v hv a he h W r hr hc hd ho
  have h₂ : (completionOrder v D : ZMod 2) = 1 := by
    apply (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide)
    exact fun e => ho ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  rw [h₁,h₂]
  decide

end SelmerRank.HigherRecord

