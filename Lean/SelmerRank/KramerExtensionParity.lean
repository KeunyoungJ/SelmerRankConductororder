import SelmerRank.QuadraticCorankAddition
import SelmerRank.TorsionFreeCorankRank
import SelmerRank.CompletionPrimitive

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The remaining arithmetic input from Dokchitser–Dokchitser,
Theorem 4.3 (Kramer), arXiv:0906.1815, PDF p. 9:
the actual 2-primary infinite Selmer corank over the quadratic field
has parity equal to the sum of the local norm indices at the base places.

The global corank addition is proved in QuadraticCorankAddition. -/
def KramerExtensionCorankParityInput : Prop :=
  ∀ (E : IsoClass K) (d : Kˣ) (h : ∀ x : K, x^2 ≠ (d:K)),
    letI : NumberField (QuadraticField d h) := quadraticNumberField d h
    (actualTwoCorank (pairClass (baseChangePair (L:=QuadraticField d h) E.out)):ZMod 2) =
      (∑ᶠ v, (finiteTwistNormIndex E d v:ZMod 2)) +
      (∑ v : NumberField.InfinitePlace K, (archTwistNormIndex E d v:ZMod 2))

theorem actualKramerCorankNonsquare_of_extension (hC : LocalConductorInput K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hK : KramerExtensionCorankParityInput (K:=K)) :
    KramerCorankNonsquare (actualTwoCorank (K:=K)) := by
  intro E d hd
  have h : ∀ x : K, x^2 ≠ (d:K) := by
    intro x hx
    have hx₀ : x ≠ 0 := by intro hz; rw [hz,zero_pow (by decide)] at hx; exact d.ne_zero hx.symm
    apply hd (Units.mk0 x hx₀)
    apply Units.ext
    exact hx.symm
  let : NumberField (QuadraticField d h) := quadraticNumberField d h
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpar := hK E d h
  have hadd := quadraticCorank_addition d h E.out 2 hC hred hI hG C hf (by decide)
  have he : pairClass E.out = E := Quotient.out_eq E
  change (actualSelmerCorank 2 (pairClass (baseChangePair (L:=QuadraticField d h) E.out)):ZMod 2) = _ at hpar
  have ht : pairClass (twistPair d E.out) = twist (squareClass d) (pairClass E.out) :=
    (twist_pair_mk d E.out).symm
  rw [hadd,ht,he,add_comm] at hpar
  exact hpar

variable {hC : LocalConductorInput K}
variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)

include hBW hR hP hred hI hG hf hGood hKT in
theorem actualRankWithoutShaGoal_of_extension_parity
    (r₄ r₅ : ℝ)
    (ho₄ : TorsionFreeUnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : TorsionFreeUnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), TorsionFreeCellOrbitEstimate R H Γ i h₀ 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), TorsionFreeCellOrbitEstimate R H Γ i h₀ 5 r₅)
    (hKTall : KramerTunnellNonsquare R)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) : RankWithoutShaGoal F₀ :=
  actualRankWithoutShaGoal_of_torsionFree_orbits R H hBW hA hR hP hred hI hG C hf hGood hKT
    r₄ r₅ ho₄ ho₅ ht₄ ht₅ hc₄ hc₅ hKTall (actualKramerCorankNonsquare_of_extension hC hred hI hG C hf hK) hGM

end SelmerRank
