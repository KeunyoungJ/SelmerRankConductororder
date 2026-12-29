import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {R ι : Type} [CommRing R] [DecidableEq ι]

/-- Restrict a multivariate polynomial to the coordinate line on which
the coordinate i varies and every other coordinate stays fixed. -/
def mvPolynomialCoordinateSlice (i : ι) (x : ι → R) :
    MvPolynomial ι R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (Function.update (Polynomial.C ∘ x) i Polynomial.X)

theorem mvPolynomialCoordinateSlice_eval (i : ι) (x : ι → R)
    (P : MvPolynomial ι R) (t : R) :
    (mvPolynomialCoordinateSlice i x P).eval t =
      MvPolynomial.eval (Function.update x i t) P := by
  change (Polynomial.evalRingHom t) (mvPolynomialCoordinateSlice i x P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialCoordinateSlice]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp =>
    simp only [map_mul,hp]
    congr 1
    by_cases h : j=i
    · subst j; simp [mvPolynomialCoordinateSlice]
    · simp [mvPolynomialCoordinateSlice,Function.update_of_ne h]

theorem mvPolynomialCoordinateSlice_derivative (i : ι) (x : ι → R)
    (P : MvPolynomial ι R) :
    (mvPolynomialCoordinateSlice i x P).derivative =
      mvPolynomialCoordinateSlice i x (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialCoordinateSlice]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.derivative_mul,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul, hp]
    by_cases h : j=i
    · subst j; simp [mvPolynomialCoordinateSlice,add_comm]
    · simp [mvPolynomialCoordinateSlice,Function.update_of_ne h,MvPolynomial.pderiv_X_of_ne h]

theorem mvPolynomialCoordinateSlice_derivative_eval (i : ι) (x : ι → R)
    (P : MvPolynomial ι R) (t : R) :
    (mvPolynomialCoordinateSlice i x P).derivative.eval t =
      MvPolynomial.eval (Function.update x i t) (MvPolynomial.pderiv i P) := by
  rw [mvPolynomialCoordinateSlice_derivative,mvPolynomialCoordinateSlice_eval]

end SelmerRank
