import SelmerRank.PfaffianSectionMatrixTable

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem pfaffianSection_matrix_row_5 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 5 j=
      pfaffianSectionMatrixTable A B 5 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial]
  all_goals
    unfold pfaffianOmegaOrderedCoefficient
    simp_rw [pfaffianSection_derivative_table]
    norm_num [pfaffianOmegaComplement,pfaffianSectionDerivativeTable,
      Fin.sum_univ_succ,Fin.sum_univ_zero,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_6 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 6 j=
      pfaffianSectionMatrixTable A B 6 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial]
  all_goals
    unfold pfaffianOmegaOrderedCoefficient
    simp_rw [pfaffianSection_derivative_table]
    norm_num [pfaffianOmegaComplement,pfaffianSectionDerivativeTable,
      Fin.sum_univ_succ,Fin.sum_univ_zero,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_7 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 7 j=
      pfaffianSectionMatrixTable A B 7 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial]
  all_goals
    unfold pfaffianOmegaOrderedCoefficient
    simp_rw [pfaffianSection_derivative_table]
    norm_num [pfaffianOmegaComplement,pfaffianSectionDerivativeTable,
      Fin.sum_univ_succ,Fin.sum_univ_zero,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_8 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 8 j=
      pfaffianSectionMatrixTable A B 8 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial]
  all_goals
    unfold pfaffianOmegaOrderedCoefficient
    simp_rw [pfaffianSection_derivative_table]
    norm_num [pfaffianOmegaComplement,pfaffianSectionDerivativeTable,
      Fin.sum_univ_succ,Fin.sum_univ_zero,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_9 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 9 j=
      pfaffianSectionMatrixTable A B 9 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial]
  all_goals
    unfold pfaffianOmegaOrderedCoefficient
    simp_rw [pfaffianSection_derivative_table]
    norm_num [pfaffianOmegaComplement,pfaffianSectionDerivativeTable,
      Fin.sum_univ_succ,Fin.sum_univ_zero,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]

end SelmerRank
