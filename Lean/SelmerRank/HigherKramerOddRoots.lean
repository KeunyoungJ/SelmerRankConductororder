import SelmerRank.HigherKramerNoRootSmall
import SelmerRank.HigherKramerOddSmall

/-! At three, the residual small conductor problem requires a rational cubic root. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def WildOddRootDimension (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p → ordPrime K v a = 0 →
      residueCharacteristic v = 3 → (2:LocalResidue v) ≠ 0 →
      localValuation v (localEquation v p).Δ ≠ 1 →
      (localConductorExponent v hC (localEquation v p) = 1 ∨
        localConductorExponent v hC (localEquation v p) = 2) →
      ∀ r : LocalField v, r^3+(p.1:LocalField v)*r+(p.2:LocalField v) = 0 →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        (localConductorExponent v hC (localEquation v p) : ZMod 2) +
        (completionOrder v (localEquation v p).Δ : ZMod 2)

theorem kramer_odd_root (hC : LocalConductorInput K)
    (H : WildOddRootDimension hC) : WildOddSmallDimension hC := by
  intro v p a
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp ha hv h₂ hg hf
  by_cases he : ∃ r : F, r^3+(p.1:F)*r+(p.2:F) = 0
  · obtain ⟨r,hr⟩ := he
    exact H v p a h hd hp ha hv h₂ hg hf r hr
  exact kramer_no_root_small v hC hv h₂ _ h p hd hf (not_exists.mp he)

end SelmerRank.HigherRecord

