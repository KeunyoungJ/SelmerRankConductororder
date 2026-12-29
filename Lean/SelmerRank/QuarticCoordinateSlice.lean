import SelmerRank.QuarticSingularMass
import Mathlib.Tactic.ComputeDegree

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def quarticPolynomialSlice (i : Fin 5) (x : Fin 5 → R) : R[X] :=
  (BinaryQuartic.ofCoeffs (fun j => if j=i then X else C (x j))).discInvariant

theorem quarticPolynomialSlice_eval (i : Fin 5) (x : Fin 5 → R) (t : R) :
    (quarticPolynomialSlice i x).eval t =
      (BinaryQuartic.ofCoeffs (Function.update x i t)).discInvariant := by
  change evalRingHom t (quarticPolynomialSlice i x) = _
  rw [quarticPolynomialSlice,← BinaryQuartic.map_discInvariant]
  congr 1
  apply BinaryQuartic.eq_of_coeff_eq <;> simp [BinaryQuartic.map,BinaryQuartic.ofCoeffs,Function.update_apply] <;>
    split <;> simp_all

set_option maxHeartbeats 3000000 in
theorem quarticPolynomialSlice_degree_le (i : Fin 5) (x : Fin 5 → R) :
    (quarticPolynomialSlice i x).natDegree ≤ 6 := by
  fin_cases i <;>
    norm_num [quarticPolynomialSlice,BinaryQuartic.ofCoeffs,BinaryQuartic.discInvariant,
      BinaryQuartic.I,BinaryQuartic.J] <;> compute_degree!

set_option maxHeartbeats 5000000 in
theorem quarticPolynomialSlice_derivative (i : Fin 5) (x : Fin 5 → R) (t : R) :
    (quarticPolynomialSlice i x).derivative.eval t =
      (BinaryQuartic.ofCoeffs (Function.update x i t)).gradientDisc i := by
  fin_cases i <;>
    norm_num [quarticPolynomialSlice,BinaryQuartic.ofCoeffs,BinaryQuartic.discInvariant,
      BinaryQuartic.I,BinaryQuartic.J,BinaryQuartic.gradientDisc,BinaryQuartic.gradientI,
      BinaryQuartic.gradientJ,Function.update_apply,Polynomial.derivative_add,Polynomial.derivative_sub,
      Polynomial.derivative_mul,Polynomial.derivative_pow] <;> ring

end SelmerRank
