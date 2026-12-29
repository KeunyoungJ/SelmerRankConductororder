import SelmerRank.CubicForbiddenPatterns
import SelmerRank.HomogeneousDiscriminant

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

/-- Coefficients of the determinant of the second derivatives of the
actual ternary cubic, in the same order as its input coefficients.
Fisher, The invariants of a genus one curve, §7.2, uses -1/2 times
this determinant as the normalized Hessian. -/
def ternaryCubicHessianCoeffs (a : Fin 10→R) : Fin 10→R :=
  ![24*(a 0*a 3*a 5)
    - 6*(a 0*a 4*a 4)
    - 8*(a 1*a 1*a 5)
    + 8*(a 1*a 2*a 4)
    - 8*(a 2*a 2*a 3),
   24*(a 0*a 3*a 8)
    - 24*(a 0*a 4*a 7)
    + 72*(a 0*a 5*a 6)
    - 8*(a 1*a 1*a 8)
    + 16*(a 1*a 2*a 7)
    - 8*(a 1*a 3*a 5)
    + 2*(a 1*a 4*a 4)
    - 24*(a 2*a 2*a 6),
   72*(a 0*a 3*a 9)
    - 24*(a 0*a 4*a 8)
    + 24*(a 0*a 5*a 7)
    - 24*(a 1*a 1*a 9)
    + 16*(a 1*a 2*a 8)
    - 8*(a 2*a 2*a 7)
    - 8*(a 2*a 3*a 5)
    + 2*(a 2*a 4*a 4),
   72*(a 0*a 6*a 8)
    - 24*(a 0*a 7*a 7)
    - 8*(a 1*a 3*a 8)
    + 24*(a 1*a 5*a 6)
    + 16*(a 2*a 3*a 7)
    - 24*(a 2*a 4*a 6)
    - 8*(a 3*a 3*a 5)
    + 2*(a 3*a 4*a 4),
   216*(a 0*a 6*a 9)
    - 24*(a 0*a 7*a 8)
    - 24*(a 1*a 3*a 9)
    - 8*(a 1*a 4*a 8)
    + 24*(a 1*a 5*a 7)
    + 24*(a 2*a 3*a 8)
    - 8*(a 2*a 4*a 7)
    - 24*(a 2*a 5*a 6)
    - 8*(a 3*a 4*a 5)
    + 2*(a 4*a 4*a 4),
   72*(a 0*a 7*a 9)
    - 24*(a 0*a 8*a 8)
    - 24*(a 1*a 4*a 9)
    + 16*(a 1*a 5*a 8)
    + 24*(a 2*a 3*a 9)
    - 8*(a 2*a 5*a 7)
    - 8*(a 3*a 5*a 5)
    + 2*(a 4*a 4*a 5),
   24*(a 1*a 6*a 8)
    - 8*(a 1*a 7*a 7)
    - 8*(a 3*a 3*a 8)
    + 8*(a 3*a 4*a 7)
    - 6*(a 4*a 4*a 6),
   72*(a 1*a 6*a 9)
    - 8*(a 1*a 7*a 8)
    + 24*(a 2*a 6*a 8)
    - 8*(a 2*a 7*a 7)
    - 24*(a 3*a 3*a 9)
    + 16*(a 3*a 5*a 7)
    + 2*(a 4*a 4*a 7)
    - 24*(a 4*a 5*a 6),
   24*(a 1*a 7*a 9)
    - 8*(a 1*a 8*a 8)
    + 72*(a 2*a 6*a 9)
    - 8*(a 2*a 7*a 8)
    - 24*(a 3*a 4*a 9)
    + 16*(a 3*a 5*a 8)
    + 2*(a 4*a 4*a 8)
    - 24*(a 5*a 5*a 6),
   24*(a 2*a 7*a 9)
    - 8*(a 2*a 8*a 8)
    - 6*(a 4*a 4*a 9)
    + 8*(a 4*a 5*a 8)
    - 8*(a 5*a 5*a 7)]

def ternaryCubicHessianMatrix (a : Fin 10→R) (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![6*a 0*x+2*a 1*y+2*a 2*z,2*a 1*x+2*a 3*y+a 4*z,2*a 2*x+a 4*y+2*a 5*z;
     2*a 1*x+2*a 3*y+a 4*z,2*a 3*x+6*a 6*y+2*a 7*z,a 4*x+2*a 7*y+2*a 8*z;
     2*a 2*x+a 4*y+2*a 5*z,a 4*x+2*a 7*y+2*a 8*z,2*a 5*x+2*a 8*y+6*a 9*z]

theorem pderiv_natConst (i : Fin 3) (k : ℕ) :
    MvPolynomial.pderiv i (k:MvPolynomial (Fin 3) R)=0 := by
  rw [← map_natCast (MvPolynomial.C : R→+*MvPolynomial (Fin 3) R),MvPolynomial.pderiv_C]

theorem pderiv_twoConst (i : Fin 3) : MvPolynomial.pderiv i (2:MvPolynomial (Fin 3) R)=0 :=
  pderiv_natConst i 2

theorem pderiv_threeConst (i : Fin 3) : MvPolynomial.pderiv i (3:MvPolynomial (Fin 3) R)=0 :=
  pderiv_natConst i 3

theorem ternaryCubicHessianMatrix_eq (a : Fin 10→R) (x y z : R) :
    ternaryCubicHessianMatrix a x y z=fun i j=>
      MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv i (MvPolynomial.pderiv j (ternaryCubicOfCoeffs a))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ternaryCubicHessianMatrix,ternaryCubicOfCoeffs,pderiv_twoConst,pderiv_threeConst] <;> ring

theorem ternaryCubicHessianCoeffs_eq (a : Fin 10→R) (x y z : R) :
    MvPolynomial.eval ![x,y,z] (ternaryCubicOfCoeffs (ternaryCubicHessianCoeffs a))=
      (ternaryCubicHessianMatrix a x y z).det := by
  rw [ternaryCubic_eval,Matrix.det_fin_three]
  simp [ternaryCubicHessianMatrix,ternaryCubicHessianCoeffs]
  ring

/-- Coefficients of the three partial derivatives, in the quadratic
monomial order x²,xy,xz,y²,yz,z². -/
def ternaryCubicDerivatives (a : Fin 10→R) : Matrix (Fin 3) (Fin 6) R :=
  !![3*a 0,2*a 1,2*a 2,a 3,a 4,a 5;
     a 1,2*a 3,a 4,3*a 6,2*a 7,a 8;
     a 2,a 4,2*a 5,a 7,2*a 8,3*a 9]

theorem ternaryCubicDerivatives_eval (a : Fin 10→R) (i : Fin 3) (x y z : R) :
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv i (ternaryCubicOfCoeffs a))=
      (ternaryCubicDerivatives a*ᵥ![x^2,x*y,x*z,y^2,y*z,z^2]) i := by
  fin_cases i <;> simp [ternaryCubicOfCoeffs,ternaryCubicDerivatives,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

def ternaryCubicDiscriminantMatrix (a : Fin 10→R) : Matrix (Fin 6) (Fin 6) R :=
  let d := ternaryCubicDerivatives a
  let h := ternaryCubicDerivatives (ternaryCubicHessianCoeffs a)
  Matrix.of ![d 0,d 1,d 2,h 0,h 1,h 2]

/-- Integer discriminant polynomial from the six partial derivatives of
the cubic and its Hessian determinant. Its normalization is the fixed
multiple -13824 of the usual Weierstrass discriminant. -/
def ternaryCubicDiscriminant (a : Fin 10→R) : R :=
  (ternaryCubicDiscriminantMatrix a).det

theorem ternaryCubicHessianCoeffs_map (a : Fin 10→R) (φ : R→+*S) :
    ternaryCubicHessianCoeffs (fun i=>φ (a i))=fun i=>φ (ternaryCubicHessianCoeffs a i) := by
  funext i
  fin_cases i <;> simp [ternaryCubicHessianCoeffs,map_add,map_sub,map_mul,map_ofNat]

theorem ternaryCubicDerivatives_map (a : Fin 10→R) (φ : R→+*S) :
    ternaryCubicDerivatives (fun i=>φ (a i))=(ternaryCubicDerivatives a).map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ternaryCubicDerivatives,Matrix.map_apply,map_mul,map_ofNat]

theorem ternaryCubicDiscriminantMatrix_map (a : Fin 10→R) (φ : R→+*S) :
    ternaryCubicDiscriminantMatrix (fun i=>φ (a i))=(ternaryCubicDiscriminantMatrix a).map φ := by
  ext i j
  have hd := ternaryCubicDerivatives_map a φ
  have hh := ternaryCubicDerivatives_map (ternaryCubicHessianCoeffs a) φ
  rw [← ternaryCubicHessianCoeffs_map] at hh
  fin_cases i <;> simp only [ternaryCubicDiscriminantMatrix,Matrix.map_apply,Matrix.of_apply] <;>
    first | exact congrFun (congrFun hd _) j | exact congrFun (congrFun hh _) j

theorem ternaryCubicDiscriminant_map (a : Fin 10→R) (φ : R→+*S) :
    φ (ternaryCubicDiscriminant a)=ternaryCubicDiscriminant (fun i=>φ (a i)) := by
  unfold ternaryCubicDiscriminant
  rw [φ.map_det,ternaryCubicDiscriminantMatrix_map]
  rfl

def ternaryCubicDiscriminantPolynomial : MvPolynomial (Fin 10) ℤ :=
  ternaryCubicDiscriminant MvPolynomial.X

theorem ternaryCubicDiscriminantPolynomial_eval (a : Fin 10→R) :
    MvPolynomial.eval a (MvPolynomial.map (Int.castRingHom R) ternaryCubicDiscriminantPolynomial)=ternaryCubicDiscriminant a := by
  rw [MvPolynomial.eval_map]
  change MvPolynomial.eval₂Hom (Int.castRingHom R) a _=_
  rw [ternaryCubicDiscriminantPolynomial,ternaryCubicDiscriminant_map]
  congr 1
  funext i
  exact MvPolynomial.eval₂Hom_X' _ _ _

end SelmerRank
