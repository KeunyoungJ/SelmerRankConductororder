import SelmerRank.HigherSectionKernel

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionDerivativeTable (A B : R) : Fin 5→Matrix (Fin 5) (Fin 5) R :=
  ![!![0,0,0,1,0;
    0,-2,0,0,0;
    0,0,0,0,0;
    1,0,0,0,0;
    0,0,0,0,0],
  !![0,0,0,0,-1;
    0,0,1,0,0;
    0,1,0,0,0;
    0,0,0,0,0;
    -1,0,0,0,0],
  !![-2*B,-A,0,0,0;
    -A,0,0,-1,0;
    0,0,2,0,0;
    0,-1,0,0,0;
    0,0,0,0,0],
  !![0,0,0,0,0;
    0,0,0,0,1;
    0,0,0,-1,0;
    0,0,-1,0,0;
    0,1,0,0,0],
  !![0,B,0,0,0;
    B,2*A,0,0,0;
    0,0,0,0,-1;
    0,0,0,2,0;
    0,0,-1,0,0]]

theorem pfaffianSection_derivative_table (A B : R) (i k r : Fin 5) :
    pfaffianDerivativeCoefficient (SectionKernel.pfaffianSection A B) i k r=
      pfaffianSectionDerivativeTable A B i k r := by
  fin_cases i <;> fin_cases k <;> fin_cases r <;>
    norm_num [pfaffianDerivativeCoefficient,pfaffianOrderedCoefficient,
      pfaffianCoordinateMatrices,pfaffianCoordinateEntry,SectionKernel.pfaffianSection,
      pfaffianSectionDerivativeTable,Fin.succAbove] <;> ring

end SelmerRank
