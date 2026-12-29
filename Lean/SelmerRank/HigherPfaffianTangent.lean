import SelmerRank.HigherPfaffianAxes
import SelmerRank.HigherPfaffianForm
import SelmerRank.PfaffianRelativePair

/-! A singular point on the cone forces the column of squared
coordinates in the discriminant matrix to vanish. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open Matrix Module
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F] [CharZero F]

theorem pfaffian_tangent_change (x : Fin 50 → F) (G : Matrix (Fin 5) (Fin 5) F)
    (t s : Fin 5 → F) :
    pfaffianDifferential (pfaffianCoordinateModel (pfaffianVectorTransform x G 1)) t s =
      pfaffianDifferential (pfaffianCoordinateModel x) (G *ᵥ t) (G *ᵥ s) := by
  have he (u : Fin 5 → F) : pfaffianEvaluation (pfaffianCoordinateModel (pfaffianVectorTransform x G 1)) u =
      pfaffianEvaluation (pfaffianCoordinateModel x) (G *ᵥ u) := by
    simpa [pfaffianForm] using pfaffian_form_transform x G 1 u
  rw [pfaffianDifferential_apply,pfaffianDifferential_apply,he,he]

theorem pfaffian_tangent_regular (hInv : FisherPfaffianRelativeInvariantInput)
    (x : Fin 50 → F) (hx : pfaffianDiscriminant x ≠ 0) :
    PfaffianTangentRegular (pfaffianCoordinateModel x) := by
  intro t ht hp
  by_contra! hr
  obtain ⟨G,hG,he,h⟩ := pfaffian_tangent_basis x t ht hp hr
  let y := pfaffianVectorTransform x G 1
  have hd : pfaffianDiscriminant y ≠ 0 := by
    rw [show y = pfaffianVectorTransform x G 1 from rfl,←pfaffianActionMatrix_field,
      pfaffianActionMatrix_charZero_relative hInv x G 1 hG (by simp),det_one,one_pow,mul_one]
    exact mul_ne_zero (pow_ne_zero _ hG) hx
  apply hd
  apply pfaffian_column_obstruction
  · apply HigherLocalModels.pfaffian_transform
    rw [mulVec_single_one,he]
    exact hp
  · intro j hj
    rw [show y = pfaffianVectorTransform x G 1 from rfl,pfaffian_tangent_change,mulVec_single_one,mulVec_single_one,he]
    exact h j hj

end SelmerRank.HigherSiegel
