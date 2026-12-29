import SelmerRank.PfaffianSectionDerivativeTable

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionMatrixTable (A B : R) : Matrix (Fin 15) (Fin 15) R :=
  !![0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0;
    0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0;
    -B,-A,0,0,0,0,0,-1,0,1,0,0,0,0,0;
    0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0;
    0,B,0,0,0,A,0,0,0,0,0,-1,1,0,0;
    0,0,2,0,0,0,0,0,0,0,0,0,0,0,0;
    A,0,0,1,0,2,0,0,0,0,0,0,0,0,0;
    0,0,0,0,1,0,3,0,0,0,0,0,0,0,0;
    B,2*A,0,0,0,0,0,4,0,1,0,0,0,0,0;
    -2*B,-A,0,0,0,0,0,1,0,0,0,0,0,0,0;
    0,0,0,0,0,0,0,0,1,0,1,0,0,0,0;
    0,-B,0,0,0,0,0,0,0,0,0,1,2,0,0;
    0,3*B,0,A,0,A,0,0,0,0,0,1,0,0,0;
    0,0,2*B,0,A,0,A,0,0,0,0,0,0,2,0;
    0,0,0,-2*B,0,-B,0,-2*A,0,0,0,0,0,0,1]

end SelmerRank
