import SelmerRank.PfaffianSectionMatrixTable

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem pfaffianSection_matrix_row_0 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 0 j=
      pfaffianSectionMatrixTable A B 0 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial,
      pfaffianOrderedCoefficient,Fin.succAbove,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_1 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 1 j=
      pfaffianSectionMatrixTable A B 1 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial,
      pfaffianOrderedCoefficient,Fin.succAbove,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_2 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 2 j=
      pfaffianSectionMatrixTable A B 2 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial,
      pfaffianOrderedCoefficient,Fin.succAbove,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_3 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 3 j=
      pfaffianSectionMatrixTable A B 3 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial,
      pfaffianOrderedCoefficient,Fin.succAbove,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]


theorem pfaffianSection_matrix_row_4 (A B : R) (j : Fin 15) :
    pfaffianDiscriminantMatrix (SectionKernel.pfaffianSection A B) 4 j=
      pfaffianSectionMatrixTable A B 4 j := by
  fin_cases j <;>
    norm_num [pfaffianDiscriminantMatrix,orderedQuadraticCoeff,pfaffianQuadraticMonomial,
      pfaffianOrderedCoefficient,Fin.succAbove,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,pfaffianSectionMatrixTable]

end SelmerRank
