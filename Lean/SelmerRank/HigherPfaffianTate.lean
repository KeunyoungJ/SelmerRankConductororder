import SelmerRank.HigherPfaffianForm

/-! Alternating form and linear changes at a marked point in
Tate coordinates, with the span matrix written first. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
open WeilPairAction
variable {F : Type} [Field F]

def tateForm (j t : F) (x : Fin 5 → F) : Mat 5 F :=
  let a := t*x 3-t*x 2+j*x 4
  !![0,a,x 4,x 3,x 2;-a,0,x 3,x 2,x 1;-x 4,-x 3,0,-x 1,0;
    -x 3,-x 2,x 1,0,x 0;-x 2,-x 1,0,-x 0,0]

def tateShift (p q m u : F) : Mat 5 F :=
  !![1,0,0,0,0;p,u^2,0,0,0;q,m*u^2,u^3,0,0;p^2,2*p*u^2,0,u^4,0;
     p*q,(q+p*m)*u^2,p*u^3,m*u^4,u^5]

def tateBasis (p q m u : F) : Mat 5 F :=
  !![1,0,0,0,0;-m,u,0,0,0;2*p-m^2,2*m*u,u^2,0,0;m*p-q,-p*u,0,u^3,0;
    -p^2+m^2*p-m*q,(q-2*m*p)*u,-p*u^2,m*u^3,u^4]

theorem tate_shift_det (p q m u : F) :
    (tateShift p q m u).det = u^14 ∧ (tateBasis p q m u).det = u^10 := by
  simp [tateShift,tateBasis,det_succ_row_zero,Fin.sum_univ_succ]
  constructor <;> ring

theorem tate_section (A B : F) (x : Fin 5 → F) :
    pfaffianForm (SectionKernel.pfaffianSection A B) x = tateForm 0 0 x +
      !![0,-B*x 0-A*x 1,0,0,0;B*x 0+A*x 1,0,0,0,0;0,0,0,0,0;0,0,0,0,0;0,0,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pfaffianForm,pfaffianEvaluation,pfaffianCoordinateModel,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,SectionKernel.pfaffianSection,tateForm,Matrix.sum_apply,Fin.sum_univ_five]
  all_goals ring

theorem tate_change [CharZero F] (A B p q m u j t : F) (h : q^2=p^3+A*p+B) (hm : 2*m*q=3*p^2+A)
    (hk : m^2-3*p=t*u^2) (hj : 2*m=j*u) (hq : 2*q= -t*u^3) (x : Fin 5 → F) :
    let H := tateBasis p q m u
    H.transpose * pfaffianForm (SectionKernel.pfaffianSection A B) (tateShift p q m u *ᵥ x) * H =
      u^7 • tateForm j t x := by
  dsimp only
  rw [tate_section]
  rw [show A = 2*m*q-3*p^2 by linear_combination -hm] at h ⊢
  rw [show B = q^2-p^3-(2*m*q-3*p^2)*p by linear_combination -h]
  rw [show q = -t*u^3/2 by linear_combination hq/2,show p = (m^2-t*u^2)/3 by linear_combination -hk/3,
    show m = j*u/2 by linear_combination hj/2]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [tateBasis,tateShift,tateForm,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_five] <;> ring

end SelmerRank.HigherSiegel
