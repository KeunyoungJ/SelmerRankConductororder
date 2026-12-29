import SelmerRank.HigherPfaffianTate

/-! An alternating model for a marked point and the two changes of
coordinates from Tate parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

def markedPfaffian (A p q : F) : Fin 50 → F :=
  ![0,q,0,p,p^2+A,0,q,0,0,-1,
    p,0,0,-1,p,1,0,0,1,0,
    0,1,0,0,0,0,-1,0,0,0,
    -1,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,-1,0,0]

def markedSkew (a b c d e f g h i j : F) : Matrix (Fin 5) (Fin 5) F :=
  !![0,a,b,c,d;-a,0,e,f,g;-b,-e,0,h,i;-c,-f,-h,0,j;-d,-g,-i,-j,0]

theorem marked_pfaffian_form (A p q : F) (x : Fin 5 → F) :
    pfaffianForm (markedPfaffian A p q) x =
      -markedSkew (x 3-p*x 1) (-x 2-q*x 0) 0 (x 1-p*x 0)
        (-(p^2+A)*x 0-p*x 1) (-x 1) (x 2-q*x 0) (x 4) (-x 1) (x 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pfaffianForm,pfaffianEvaluation,pfaffianCoordinateModel,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,markedPfaffian,markedSkew,Matrix.sum_apply,Fin.sum_univ_five] <;> ring

def markedTateForm (j t z w K : F) (x : Fin 5 → F) : Matrix (Fin 5) (Fin 5) F :=
  markedSkew (x 3-z*x 1) (-x 2-K*x 0) 0 (x 1-z*x 0)
    (j*x 2+(t-z)*(x 1+z*x 0)) (-x 1) (x 2-w*x 0) (x 4) (-x 1) (x 0)

def markedTateShift (p q m u : F) : Matrix (Fin 5) (Fin 5) F :=
  !![1,0,0,0,0;p,u^2,0,0,0;q,m*u^2,u^3,0,0;p^2,2*p*u^2,0,u^4,0;m,0,0,0,u]

def markedTateBasis (p m u : F) : Matrix (Fin 5) (Fin 5) F :=
  !![u,-m,0,0,0;0,1,0,0,0;0,0,u,0,0;0,0,p*u,u^3,0;0,-p,m*u,0,u^2]

theorem marked_tate_det (p q m u : F) :
    (markedTateShift p q m u).det = u^10 ∧ (markedTateBasis p m u).det = u^7 := by
  simp [markedTateShift,markedTateBasis,det_succ_row_zero,Fin.sum_univ_succ]
  constructor <;> ring

theorem marked_tate_change [CharZero F] (A p q m u j t z w : F)
    (hm : 2*m*q=3*p^2+A) (hk : m^2-3*p=t*u^2) (hj : 2*m=j*u) (hq : 2*q= -t*u^3)
    (x : Fin 5 → F) :
    let H := markedTateBasis p m u
    H.transpose * pfaffianForm (markedPfaffian A (p+u^2*z) (q+m*u^2*z+u^3*w))
      (markedTateShift p q m u *ᵥ x) * H = -(u^5 • markedTateForm j t z w (w+j*z-t) x) := by
  dsimp only
  rw [marked_pfaffian_form,show A = 2*m*q-3*p^2 by linear_combination -hm,
    show q = -t*u^3/2 by linear_combination hq/2,show p = (m^2-t*u^2)/3 by linear_combination -hk/3,
    show m = j*u/2 by linear_combination hj/2]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [markedTateBasis,markedTateShift,markedTateForm,markedSkew,Matrix.mul_apply,Matrix.mulVec,
      dotProduct,Fin.sum_univ_five] <;> ring

end SelmerRank.HigherSiegel
