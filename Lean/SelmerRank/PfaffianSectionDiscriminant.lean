import SelmerRank.PfaffianSectionMinors8

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem pfaffianSection_discriminant (A B : R) :
    pfaffianDiscriminant (SectionKernel.pfaffianSection A B)=-512*(4*A^3+27*B^2) := by
  unfold pfaffianDiscriminant
  rw [pfaffianSection_matrix_table]
  have he : pfaffianSectionMatrixTable A B=pfaffianSectionMinor51 A B := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he,pfaffianSectionMinor51_det]
  ring

end SelmerRank
