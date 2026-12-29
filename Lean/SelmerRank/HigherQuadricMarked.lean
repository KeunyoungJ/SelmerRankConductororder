import SelmerRank.HigherQuadricForm

/-! A degree-four model marked by a rational point. The coordinates
are chosen so that the affine point at infinity is visible even
when the marked point has nonintegral coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

def markedQuadric (A p q : F) : Fin 20 → F :=
  ![-2*q,0,-1,-p,0,0,1,0,0,0,-2*(p^2+A),-p,0,-q,-2,0,0,0,1,0]

def markedSource (p q m : F) : Matrix (Fin 4) (Fin 4) F :=
  !![1,0,0,0;p,1,0,0;q,m,1,0;p^2,2*p,0,1]

def markedTarget (p q m : F) : Matrix (Fin 4) (Fin 4) F :=
  !![1,0,0,0;p,1,0,0;q,m,1,0;m,0,0,1]

def markedSourcePair (p : F) : Matrix (Fin 2) (Fin 2) F := !![1,0;-p,1]
def markedTargetPair (m : F) : Matrix (Fin 2) (Fin 2) F := !![1,0;m,1]

def markedF (u : Fin 4 → F) := u 0 * u 3 - u 1 ^ 2
def markedG (q m k : F) (u : Fin 4 → F) :=
  u 2*(u 2+2*m*u 1+2*q*u 0)-u 1*u 3+k*u 1^2

def markedF' (z K : F) (u : Fin 4 → F) :=
  (u 1-z*u 0)*u 3-u 0*(u 2+K*u 0)

def markedG' (m k z w : F) (u : Fin 4 → F) :=
  (u 2-w*u 0)*u 3+2*m*u 0*u 2+k*u 0*(u 1+z*u 0)-u 1^2-z*u 0*u 1-z^2*u 0^2

theorem marked_det (p q m : F) :
    (markedSource p q m).det = 1 ∧ (markedTarget p q m).det = 1 ∧
      (markedSourcePair p).det = 1 ∧ (markedTargetPair m).det = 1 := by
  simp [markedSource,markedTarget,markedSourcePair,markedTargetPair,det_succ_row _ (0:Fin 4),
    Fin.sum_univ_four,det_fin_three,det_fin_two,submatrix_apply,Fin.succAbove]

theorem marked_source (A B p q m k : F) (h : q^2=p^3+A*p+B)
    (hm : 2*m*q=3*p^2+A) (hk : k=m^2-3*p) (u : Fin 4 → F) :
    quadricForm (SectionKernel.quadricSection A B) (markedSource p q m *ᵥ u) =
      markedSourcePair p *ᵥ (2 • ![markedF u,markedG q m k u]) := by
  funext i
  fin_cases i <;> simp [quadricForm,quadricTensor,quadricCoordinates,SectionKernel.quadricSection,
    markedSource,markedSourcePair,markedF,markedG,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_two]
  · ring
  · linear_combination 2*u 0^2*h + 2*u 0*u 1*hm - 2*u 1^2*hk

theorem marked_target (A p q m k z w : F) (hm : 2*m*q=3*p^2+A) (hk : k=m^2-3*p)
    (u : Fin 4 → F) :
    quadricForm (markedQuadric A (p+z) (q+m*z+w)) (markedTarget p q m *ᵥ u) =
      markedTargetPair m *ᵥ (2 • ![markedF' z (w+2*m*z+2*q) u,markedG' m k z w u]) := by
  funext i
  fin_cases i <;> simp [quadricForm,quadricTensor,quadricCoordinates,markedQuadric,
    markedTarget,markedTargetPair,markedF',markedG',Matrix.mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_two]
  · ring
  · linear_combination 2*u 0^2*hm - 2*u 0*(u 1+z*u 0)*hk

end SelmerRank.HigherSiegel
