import SelmerRank.HigherKramerNoTorsion
import SelmerRank.HigherKramerUnramifiedDimension

/-! The remaining tame unramified norm index only concerns models
with rational two-torsion over the completion. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def TameRootDimension (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p →
      ordPrime K v a = 0 → 5 ≤ residueCharacteristic v →
      localConductorExponent v hC (localEquation v p) ≠ 0 →
      (∃ x : LocalField v, x^3+(p.1:LocalField v)*x+(p.2:LocalField v) = 0) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        (localConductorExponent v hC (localEquation v p) : ZMod 2) +
          (completionOrder v (localEquation v p).Δ : ZMod 2)

theorem kramer_root_dimension (hC : LocalConductorInput K) (H : TameRootDimension hC) :
    TameUnramifiedDimension hC := by
  intro v p a
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp ha hv hc
  by_cases he : ∃ x : LocalField v, x^3+(p.1:LocalField v)*x+(p.2:LocalField v) = 0
  · exact H v p a h hd hp ha hv hc he
  push Not at he
  have h₁ := kramer_tame_six v hv
  rw [kramer_nonroot_order v hC p h₁ hp hd hc he]
  exact congrArg (fun n : ℕ => (n:ZMod 2)) (kramer_nonroot_norm v _ h _ _ hd he h₁)

end SelmerRank.HigherRecord

