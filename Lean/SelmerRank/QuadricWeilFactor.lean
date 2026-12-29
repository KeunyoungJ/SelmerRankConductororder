import SelmerRank.QuadricWeilMeasure
import SelmerRank.QuadricWeilCalibration
import SelmerRank.HigherWeilLocalFactor

/-! The same action determinant in the local division mass and in the
global product of finite and archimedean scalars. The twenty coefficient
coordinates contribute the covolume to the twentieth power. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
noncomputable section
open NumberField Matrix MeasureTheory
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.QuadricWeilFactor
open HigherWeilLocalFactor QuadricWeilTangent QuadricWeilCalibration
open QuadricWeilMeasure QuadricWeilCoords QuadricWeilAdeles
open QuarticPoint (WeilPGL2Input)

variable {K : Type} [Field K] [NumberField K]

local instance localCharZero (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

theorem local_factor (v : FinitePrime K) (hM : MattuckInput K)
    (E : WeierstrassCurve (LocalField v)) [E.IsElliptic]
    (x : Fin 20 → LocalField v) (U : Matrix (Fin 20) (Fin 2) (LocalField v))
    (hU : jac x * U = 1) :
    ‖(quadricAugment (quotientTangent x) U).det‖ * representationGoodFactor (primeNorm v) 4 *
      ((Nat.card (DivisionQuotient E.toAffine.Point 4) : ℝ) / Nat.card (Torsion v E 4)) =
        finite sectionJacobian 4 v := by
  rw [jac_of_rightInverse x U hU]
  exact division_factor v E sectionJacobian hM 4 (by decide)

theorem local_orbits (v : FinitePrime K) (hM : MattuckInput K)
    (E : WeierstrassCurve (LocalField v)) [E.IsElliptic]
    (x : Fin 20 → LocalField v) (U : Matrix (Fin 20) (Fin 2) (LocalField v))
    (hU : jac x * U = 1) {O : Type} (s : O → ℕ)
    (hO : Nat.card O = Nat.card (DivisionQuotient E.toAffine.Point 4))
    (hs : ∀ o, s o = Nat.card (Torsion v E 4)) :
    ENNReal.ofReal ‖(quadricAugment (quotientTangent x) U).det‖ *
        ENNReal.ofReal (representationGoodFactor (primeNorm v) 4) *
        (∑' o : O, (s o:ℝ≥0∞)⁻¹) = ENNReal.ofReal (finite sectionJacobian 4 v) := by
  rw [jac_of_rightInverse x U hU]
  exact orbit_factor v E sectionJacobian hM 4 (by decide) s hO hs

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

def coefficient (J : ℚ) (D : Set (QuadricWeilAdeles.Group K)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖scalar J 4‖ ^ Module.finrank ℚ K) *
    ENNReal.ofReal (∏' v : FinitePrime K, finite J 4 v) *
    mixed sectionMap sectionMap_right embedding D / CubicWeilUnfold.scalar K ^ 20

theorem coefficient_eq (hW : WeilPGL2Input K) {J : ℚ} (hJ : J ≠ 0)
    {D : Set (QuadricWeilAdeles.Group K)} (hD : MeasurableSet D)
    (hd : WeilExtension.RightDomain (δGroup K) D) :
    coefficient J D = 4 / CubicWeilUnfold.scalar K ^ 2 := by
  have h := normalized_volume hW (mixed sectionMap sectionMap_right embedding)
    sectionMap sectionMap_right embedding
    (mixed_preserving sectionMap sectionMap_right embedding) hD hd
  rw [coefficient,← ENNReal.ofReal_mul (by positivity),
    HigherWeilLocalFactor.product K hJ (by decide : (4:ℕ) ≠ 0),
    ← CubicWeilUnfold.localFactor]
  conv_rhs => rw [← h]
  simp only [div_eq_mul_inv,ENNReal.inv_pow]
  rw [show 20 = 18 + 2 from rfl,pow_add]
  simp only [mul_assoc]

theorem section_coefficient (hW : WeilPGL2Input K)
    {D : Set (QuadricWeilAdeles.Group K)} (hD : MeasurableSet D)
    (hd : WeilExtension.RightDomain (δGroup K) D) :
    coefficient sectionJacobian D = 4 / CubicWeilUnfold.scalar K ^ 2 :=
  coefficient_eq hW sectionJacobian_ne hD hd

theorem raw_coefficient (hW : WeilPGL2Input K)
    {D : Set (QuadricWeilAdeles.Group K)} (hD : MeasurableSet D)
    (hd : WeilExtension.RightDomain (δGroup K) D) :
    coefficient rawJacobian D = 4 / CubicWeilUnfold.scalar K ^ 2 :=
  coefficient_eq hW rawJacobian_ne hD hd

end SelmerRank.QuadricWeilFactor
