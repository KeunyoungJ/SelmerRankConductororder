import SelmerRank.MvPolynomialCoordinateSlice
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

def mvPolynomialAffineLine (a b : ι → R) : MvPolynomial ι R →+* R[X] :=
  MvPolynomial.eval₂Hom C (fun i=>C (a i)*X+C (b i))

theorem mvPolynomialAffineLine_derivative (a b : ι → R) (P : MvPolynomial ι R) :
    (mvPolynomialAffineLine a b P).derivative=
      ∑ i, C (a i)*mvPolynomialAffineLine a b (MvPolynomial.pderiv i P) := by
  let φ := mvPolynomialAffineLine a b
  change (φ P).derivative=_
  induction P using MvPolynomial.induction_on with
  | C c => simp [φ,mvPolynomialAffineLine]
  | add p q hp hq =>
    rw [map_add,Polynomial.derivative_add,hp,hq,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add,map_add,mul_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.derivative_mul,hp]
    have hX : φ (MvPolynomial.X j) = C (a j)*X+C (b j) := by simp [φ,mvPolynomialAffineLine]
    have hd : (φ (MvPolynomial.X j)).derivative=C (a j) := by rw [hX]; simp
    rw [hd,Finset.sum_mul]
    have hsum : (∑ i, C (a i)*φ (p*MvPolynomial.pderiv i (MvPolynomial.X j))) =
        φ p*C (a j) := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hi
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hi)]
      · simp
    rw [← hsum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [MvPolynomial.pderiv_mul,map_add,map_mul,mul_add,mul_assoc]
    rfl

omit [Fintype ι] [DecidableEq ι] in
theorem mvPolynomialAffineLine_eval (a b : ι → R) (P : MvPolynomial ι R) (t : R) :
    (mvPolynomialAffineLine a b P).eval t=MvPolynomial.eval (fun i=>a i*t+b i) P := by
  change evalRingHom t (mvPolynomialAffineLine a b P)=_
  induction P using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialAffineLine]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,hp]; congr 1; simp [mvPolynomialAffineLine]

theorem mvPolynomialAffineLine_derivative_eval (a b : ι → R) (P : MvPolynomial ι R) (t : R) :
    (mvPolynomialAffineLine a b P).derivative.eval t=
      ∑ i, a i*MvPolynomial.eval (fun j=>a j*t+b j) (MvPolynomial.pderiv i P) := by
  rw [mvPolynomialAffineLine_derivative]
  change evalRingHom t (∑ i, _)=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (C (a i)*mvPolynomialAffineLine a b (MvPolynomial.pderiv i P)).eval t=_
  rw [Polynomial.eval_mul,Polynomial.eval_C,mvPolynomialAffineLine_eval]

end SelmerRank
