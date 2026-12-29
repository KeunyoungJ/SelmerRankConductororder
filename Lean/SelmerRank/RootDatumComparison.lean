import SelmerRank.PrimitiveLocalRecords
import SelmerRank.ClassTwistFlags

set_option autoImplicit false
noncomputable section
open NumberField WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev RootTestDatum := ℕ × ℕ × ZMod 2 × ZMod 2 × ZMod 2

def rootDatumCost {K : Type} [Field K] [NumberField K]
    (v : FinitePrime K) (b : RootTestDatum) : ℝ :=
  primeNorm v^((b.2.1:ℤ)-(b.1:ℤ))

def rootDatumRatio (b : RootTestDatum) : ZMod 2 :=
  b.2.2.2.1 + b.2.2.1 + b.2.2.2.2

theorem rootDatumCost_pos (v : FinitePrime K) (b : RootTestDatum) :
    0 < rootDatumCost v b := zpow_pos (primeNorm_pos v) _

theorem rootDatumCost_class {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (v : FinitePrime K) (E : IsoClass K) (d : Kˣ) :
    rootDatumCost v (localRootTestData R v d (classLocalPair v E)) =
      (actualConductorData hC).localRatio E d v := by
  unfold rootDatumCost localRootTestData WildExponents.localRatio
  rw [classLocalPair_conductor,classLocalPair_twist_conductor]

theorem rootDatumRatio_class {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (v : FinitePrime K) (E : IsoClass K) (d : Kˣ) :
    rootDatumRatio (localRootTestData R v d (classLocalPair v E)) = ramifiedRatioBit R E d v :=
  (ramifiedRatioBit_local R H E d v).symm

theorem integralLocalPair_twist_equation (v : FinitePrime K) (d : Kˣ)
    (p : Pair K) (hp : 0 ≤ contentOrder v p) :
    localTwistEquation v d (integralLocalPair v p hp) = (shortCurve (twistPair d p))⁄(LocalField v) := by
  ext <;> simp [localTwistEquation,integralLocalPair,shortCurve,twistPair,WeierstrassCurve.baseChange]

theorem integralLocalPair_discUnit (v : FinitePrime K) (p : Pair K) (hp : 0 ≤ contentOrder v p) :
    localDiscUnit v (integralLocalPair v p hp) = finiteUnitsMap v (shortCurve p).Δ' := by
  unfold localDiscUnit
  rw [dite_eq_left (localEquation_nonsingular v _ (integralLocalPair_nonsingular v p hp))]
  apply Units.ext
  rw [Units.val_mk0,integralLocalPair_equation]
  exact map_Δ _ _

theorem localRootTestData_representative {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (v : FinitePrime K) (d : Kˣ) (p : Pair K) (hp : 0 ≤ contentOrder v p) :
    localRootTestData R v d (integralLocalPair v p hp) =
      localRootTestData R v d (classLocalPair v (pairClass p)) := by
  let E := pairClass p
  have hclass : Quotient.mk (scale K 2) p = E := rfl
  have htwist : Quotient.mk (scale K 2) (twistPair d p) = twist (squareClass d) E := by
    rw [← hclass,twist_pair_mk]
  unfold localRootTestData
  rw [integralLocalPair_equation,integralLocalPair_twist_equation,integralLocalPair_discUnit,
    classLocalPair_conductor,classLocalPair_twist_conductor,classLocalPair_twist_rootBit,classLocalPair_equation,
    ← actualConductor_representative v hC E p hclass,← actualConductor_representative v hC _ _ htwist,
    ← finiteRootBit_representative R v _ _ htwist,
    ← finiteRootBit_representative R v E _ (primitiveRepresentative_class v E),
    finiteRootBit_representative R v E p hclass,
    classLocalPair_discUnit]
  have hh := finiteHilbert_disc_invariant H v d p (primitiveRepresentative v E)
    (hclass.trans (primitiveRepresentative_class v E).symm)
  change normBit (finiteUnitsMap v d) (finiteUnitsMap v (shortCurve p).Δ') =
    normBit (finiteUnitsMap v d) (finiteUnitsMap v (shortCurve (primitiveRepresentative v E)).Δ') at hh
  rw [hh]

theorem prescribedLocalPair_rootDatum {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (a c : IntegralContent K) (p : Pair K) (v : FinitePrime K) (d : Kˣ)
    (h : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K)) :
    localRootTestData R v d (prescribedLocalPair a c p v h) =
      localRootTestData R v d (classLocalPair v (pairClass p)) := by
  unfold prescribedLocalPair
  rw [localRootTestData_representative R H,normalizedAt_class]

end SelmerRank
