import SelmerRank.HilbertCharacter
import SelmerRank.ConductorDiscriminant
import SelmerRank.ConductorInvariance

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Filter
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- Local epsilon-factor sign represented additively in Z/2.
The local assertions record isomorphism invariance, good reduction,
and the unramified quadratic twist formula for the conductor and sign.
The analytic epsilon-factor itself is an external input. -/
structure LocalRootNumberInput (hC : LocalConductorInput K) where
  bit : (v : FinitePrime K) → WeierstrassCurve (LocalField v) → ZMod 2
  change : ∀ (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
    (D : VariableChange (LocalField v)), W.Δ ≠ 0 → bit v (D • W) = bit v W
  good : ∀ (v : FinitePrime K) (W : WeierstrassCurve (LocalField v)), W.Δ ≠ 0 →
    localConductorExponent v hC W = 0 → bit v W = 0
  unramified_twist : ∀ (v : FinitePrime K) (p : Pair K) (d : Kˣ),
    ¬ finiteRamified v d →
    localConductorExponent v hC ((shortCurve (twistPair d p))⁄(LocalField v)) =
      localConductorExponent v hC ((shortCurve p)⁄(LocalField v)) ∧
    bit v ((shortCurve (twistPair d p))⁄(LocalField v)) + bit v ((shortCurve p)⁄(LocalField v)) =
      (localConductorExponent v hC ((shortCurve p)⁄(LocalField v)) : ZMod 2) *
        finiteHilbertBit v d (globalUniformizer v)

variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

def finiteRootBit (E : IsoClass K) (v : FinitePrime K) : ZMod 2 :=
  R.bit v (localClassCurve v E)

theorem finiteRootBit_representative (v : FinitePrime K) (E : IsoClass K)
    (p : Pair K) (hp : Quotient.mk (scale K 2) p = E) :
    finiteRootBit R E v = R.bit v ((shortCurve p)⁄(LocalField v)) := by
  obtain ⟨D,hD⟩ := localClassCurve_change v hp
  rw [← hD,R.change v _ D (localClassCurve_disc_ne_zero v E),finiteRootBit]

theorem finiteRootBit_good (E : IsoClass K) (v : FinitePrime K)
    (hv : (actualConductorData hC).exponent E v = 0) :
    finiteRootBit R E v = 0 :=
  R.good v _ (localClassCurve_disc_ne_zero v E) ((actualConductor_exponent_eq hC E v).symm ▸ hv)

theorem finiteRootBit_support (E : IsoClass K) :
    (finiteRootBit R E).HasFiniteSupport :=
  (eventually_cofinite.mp ((actualConductorData hC).exponent_cofinite E)).subset
    (fun v hv hz => hv (finiteRootBit_good R E v hz))

/-- All infinite local signs of an elliptic curve are -1.
This archimedean contribution depends only on the field. -/
def globalRootBit (E : IsoClass K) : ZMod 2 :=
  (∑ᶠ v, finiteRootBit R E v) + Nat.card (NumberField.InfinitePlace K)

def rootNegative (E : IsoClass K) : Bool := decide (globalRootBit R E = 1)

theorem globalRootBit_twist_add (E : IsoClass K) (d : Kˣ) :
    globalRootBit R (twist (squareClass d) E) + globalRootBit R E =
    ∑ᶠ v, (finiteRootBit R (twist (squareClass d) E) v + finiteRootBit R E v) := by
  rw [globalRootBit,globalRootBit,
    finsum_add_distrib (finiteRootBit_support R _) (finiteRootBit_support R _)]
  have hc : ∀ x : ZMod 2, x+x = 0 := fun x => by
    fin_cases x <;> decide
  rw [add_add_add_comm,hc,add_zero]

theorem actualUnramifiedTwist (E : IsoClass K) (d : Kˣ) (v : FinitePrime K)
    (hv : ¬ finiteRamified v d) :
    (actualConductorData hC).exponent (twist (squareClass d) E) v =
      (actualConductorData hC).exponent E v ∧
    finiteRootBit R (twist (squareClass d) E) v + finiteRootBit R E v =
      ((actualConductorData hC).exponent E v : ZMod 2) *
        finiteHilbertBit v d (globalUniformizer v) := by
  have he : Quotient.mk (scale K 2) (twistPair d E.out) = twist (squareClass d) E := by
    rw [← twist_pair_mk,Quotient.out_eq E]
  rw [actualConductor_representative v hC _ _ he,
    actualConductor_representative v hC E E.out (Quotient.out_eq E),
    finiteRootBit_representative R v _ _ he,
    finiteRootBit_representative R v E E.out (Quotient.out_eq E)]
  exact R.unramified_twist v E.out d hv

def actualTwistCost (H : HilbertInput K) (E : IsoClass K) (d : Kˣ) : ℝ :=
  ∏ v ∈ ramifiedPlaces H d, (actualConductorData hC).localRatio E d v

theorem actualTwistCost_identity (R : LocalRootNumberInput hC) (H : HilbertInput K) (E : IsoClass K) (d : Kˣ) :
    ((actualConductorData hC).candidateNorm (twist (squareClass d) E) : ℝ) =
      ((actualConductorData hC).candidateNorm E : ℝ) * actualTwistCost (hC := hC) H E d := by
  apply (actualConductorData hC).norm_ratio_on
  intro v hv
  exact (actualUnramifiedTwist R E d v (by simpa using hv)).1

theorem rootNegative_ne_iff (E E' : IsoClass K) :
    rootNegative R E ≠ rootNegative R E' ↔ globalRootBit R E + globalRootBit R E' = 1 := by
  unfold rootNegative
  generalize globalRootBit R E = a
  generalize globalRootBit R E' = b
  fin_cases a <;> fin_cases b <;> decide

end SelmerRank
