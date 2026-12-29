import SelmerRank.PfaffianWeilFive
import SelmerRank.PfaffianWeilCalibration
import SelmerRank.HigherWeilLocalFactor

/-! The same action determinant in the local division mass and in the
global product of finite and archimedean scalars. The fifty coefficient
coordinates contribute the covolume to the fiftieth power. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
noncomputable section
open NumberField Matrix MeasureTheory
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.PfaffianWeilFactor
open HigherWeilLocalFactor PfaffianWeilTangent PfaffianWeilCalibration
open PfaffianWeilFive PfaffianWeilAdeles PfaffianWeilTransport
open QuarticPoint (WeilPGL2Input)

variable (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair)
    (hInv : FisherPfaffianRelativeInvariantInput)
variable {K : Type} [Field K] [NumberField K]

local instance localCharZero (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

include hInv in
theorem local_factor (v : FinitePrime K) (hM : MattuckInput K)
    (E : WeierstrassCurve (LocalField v)) [E.IsElliptic]
    (x : Fin 50 → LocalField v) (U : Matrix (Fin 50) (Fin 2) (LocalField v))
    (hU : jac hD N x * U = 1) :
    ‖(pfaffianAugment (quotientTangent x) U).det‖ * representationGoodFactor (primeNorm v) 5 *
      ((Nat.card (DivisionQuotient E.toAffine.Point 5) : ℝ) / Nat.card (Torsion v E 5)) =
        finite sectionJacobian 5 v := by
  rw [jac_of_rightInverse hD N hInv x U hU]
  exact division_factor v E sectionJacobian hM 5 (by decide)

include hInv in
theorem local_orbits (v : FinitePrime K) (hM : MattuckInput K)
    (E : WeierstrassCurve (LocalField v)) [E.IsElliptic]
    (x : Fin 50 → LocalField v) (U : Matrix (Fin 50) (Fin 2) (LocalField v))
    (hU : jac hD N x * U = 1) {O : Type} (s : O → ℕ)
    (hO : Nat.card O = Nat.card (DivisionQuotient E.toAffine.Point 5))
    (hs : ∀ o, s o = Nat.card (Torsion v E 5)) :
    ENNReal.ofReal ‖(pfaffianAugment (quotientTangent x) U).det‖ *
        ENNReal.ofReal (representationGoodFactor (primeNorm v) 5) *
        (∑' o : O, (s o:ℝ≥0∞)⁻¹) = ENNReal.ofReal (finite sectionJacobian 5 v) := by
  rw [jac_of_rightInverse hD N hInv x U hU]
  exact orbit_factor v E sectionJacobian hM 5 (by decide) s hO hs

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

def coefficient (J : ℚ) (D : Set (PGroup K)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖scalar J 5‖ ^ Module.finrank ℚ K) *
    ENNReal.ofReal (∏' v : FinitePrime K, finite J 5 v) *
    mixedMeasure K D / CubicWeilUnfold.scalar K ^ 50

theorem coefficient_eq (hW : WeilPGL2Input K) {J : ℚ} (hJ : J ≠ 0)
    {D : Set (PGroup K)} (hD' : MeasurableSet D)
    (hd : WeilExtension.RightDomain (δGroup K) D) :
    coefficient J D = 5 / CubicWeilUnfold.scalar K ^ 2 := by
  have h := measure_five hW hD' hd
  have hp := (HigherWeilFinite.product (K:=K) (n:=5) (by decide)).1.pow 2
  have he : (∏' v : FinitePrime K, representationGoodFactor (primeNorm v) 5) =
      HigherWeilFinite.localProduct K 5 ^ 2 := hp.tprod_eq
  rw [coefficient,← ENNReal.ofReal_mul (by positivity),
    HigherWeilLocalFactor.product K hJ (by decide : (5:ℕ) ≠ 0),he,ENNReal.ofReal_pow
      (HigherWeilFinite.product (K:=K) (n:=5) (by decide)).2.le]
  rw [measure_eq,Measure.smul_apply,smul_eq_mul] at h
  conv_rhs => rw [← h]
  simp only [div_eq_mul_inv,ENNReal.inv_pow]
  rw [show 50 = 48 + 2 from rfl,pow_add]
  ac_rfl

theorem section_coefficient (hW : WeilPGL2Input K)
    {D : Set (PGroup K)} (hD' : MeasurableSet D)
    (hd : WeilExtension.RightDomain (δGroup K) D) :
    coefficient sectionJacobian D = 5 / CubicWeilUnfold.scalar K ^ 2 :=
  coefficient_eq hW sectionJacobian_ne hD' hd

include hInv in
theorem raw_coefficient (hW : WeilPGL2Input K)
    {D : Set (PGroup K)} (hD' : MeasurableSet D)
    (hd : WeilExtension.RightDomain (δGroup K) D) :
    coefficient (rawJacobian hD N) D = 5 / CubicWeilUnfold.scalar K ^ 2 :=
  coefficient_eq hW (rawJacobian_ne hD N hInv) hD' hd

end SelmerRank.PfaffianWeilFactor

