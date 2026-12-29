import SelmerRank.PfaffianSectionMatrixRows0
import SelmerRank.PfaffianSectionMatrixRows1
import SelmerRank.PfaffianSectionMatrixRows2

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem pfaffianSection_matrix_table (A B : R) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B)=pfaffianSectionMatrixTable A B := by
  ext i j
  fin_cases i
  · exact pfaffianSection_matrix_row_0 A B j
  · exact pfaffianSection_matrix_row_1 A B j
  · exact pfaffianSection_matrix_row_2 A B j
  · exact pfaffianSection_matrix_row_3 A B j
  · exact pfaffianSection_matrix_row_4 A B j
  · exact pfaffianSection_matrix_row_5 A B j
  · exact pfaffianSection_matrix_row_6 A B j
  · exact pfaffianSection_matrix_row_7 A B j
  · exact pfaffianSection_matrix_row_8 A B j
  · exact pfaffianSection_matrix_row_9 A B j
  · exact pfaffianSection_matrix_row_10 A B j
  · exact pfaffianSection_matrix_row_11 A B j
  · exact pfaffianSection_matrix_row_12 A B j
  · exact pfaffianSection_matrix_row_13 A B j
  · exact pfaffianSection_matrix_row_14 A B j

end SelmerRank
