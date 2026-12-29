import SelmerRank.PolynomialDegreeTop
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def coefficientVectorPolynomial {n : ℕ} (w : Fin n → R) : R[X] :=
  ∑ i : Fin n, monomial i.val (w i)

theorem coefficientVectorPolynomial_coeff {n : ℕ} (w : Fin n → R) (i : Fin n) :
    (coefficientVectorPolynomial w).coeff i.val = w i := by
  rw [coefficientVectorPolynomial,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [coeff_monomial,ite_eq_right]
    exact fun he=>h (Fin.ext he)
  · simp

theorem coefficientVectorPolynomial_coeff_outside {n : ℕ} (w : Fin n → R) (k : ℕ) (hk : n≤k) :
    (coefficientVectorPolynomial w).coeff k=0 := by
  rw [coefficientVectorPolynomial,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial,ite_eq_right]
  exact fun h=>by omega

theorem coefficientVectorPolynomial_degree {n : ℕ} (w : Fin n → R) :
    (coefficientVectorPolynomial w).natDegree≤n-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_monomial]
  split <;> omega

theorem coefficientVectorPolynomial_injective (n : ℕ) :
    Function.Injective (coefficientVectorPolynomial (R:=R) (n:=n)) := by
  intro a b h
  funext i
  rw [← coefficientVectorPolynomial_coeff a i,← coefficientVectorPolynomial_coeff b i,h]

theorem coefficientVectorPolynomial_zero (n : ℕ) :
    coefficientVectorPolynomial (0 : Fin n → R)=0 := by
  simp [coefficientVectorPolynomial]

theorem coefficientVectorPolynomial_mul {n : ℕ} (w : Fin n → R) (p : R[X]) :
    coefficientVectorPolynomial w*p=∑ i : Fin n, C (w i)*(X^i.val*p) := by
  rw [coefficientVectorPolynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,mul_assoc]

end SelmerRank
