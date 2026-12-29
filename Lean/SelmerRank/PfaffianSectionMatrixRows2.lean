import SelmerRank.PfaffianSectionMatrixTable

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem pfaffianSection_matrix_row_10 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 10 j=
      pfaffianSectionMatrixTable A B 10 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial]
  all_goals
    unfold pfaffianOmegaOrderedCoefficient
    simp_rw [pfaffianSection_derivative_table]
    norm_num [pfaffianOmegaComplement,pfaffianSectionDerivativeTable,
      Fin.sum_univ_succ,Fin.sum_univ_zero,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_11 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 11 j=
      pfaffianSectionMatrixTable A B 11 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial]
  all_goals
    unfold pfaffianOmegaOrderedCoefficient
    simp_rw [pfaffianSection_derivative_table]
    norm_num [pfaffianOmegaComplement,pfaffianSectionDerivativeTable,
      Fin.sum_univ_succ,Fin.sum_univ_zero,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_12 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 12 j=
      pfaffianSectionMatrixTable A B 12 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial]
  all_goals
    unfold pfaffianOmegaOrderedCoefficient
    simp_rw [pfaffianSection_derivative_table]
    norm_num [pfaffianOmegaComplement,pfaffianSectionDerivativeTable,
      Fin.sum_univ_succ,Fin.sum_univ_zero,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]
  all_goals ring


theorem pfaffianSection_matrix_row_13 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 13 j=
      pfaffianSectionMatrixTable A B 13 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial]
  all_goals
    unfold pfaffianOmegaOrderedCoefficient
    simp_rw [pfaffianSection_derivative_table]
    norm_num [pfaffianOmegaComplement,pfaffianSectionDerivativeTable,
      Fin.sum_univ_succ,Fin.sum_univ_zero,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_14 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 14 j=
      pfaffianSectionMatrixTable A B 14 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial]
  all_goals
    unfold pfaffianOmegaOrderedCoefficient
    simp_rw [pfaffianSection_derivative_table]
    norm_num [pfaffianOmegaComplement,pfaffianSectionDerivativeTable,
      Fin.sum_univ_succ,Fin.sum_univ_zero,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]
  all_goals ring

end SelmerRank
