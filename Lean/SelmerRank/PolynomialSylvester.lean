import SelmerRank.PolynomialCoefficientVector
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.Coprime.Basic

set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank

variable {R S : Type} [CommRing R] [CommRing S]

/-- The Sylvester matrix is indexed by coefficients in increasing degree.
Its first n columns are shifts of p and the remaining m columns shifts of q. -/
def polynomialSylvester (m n : ℕ) (p q : R[X]) : Matrix (Fin (n+m)) (Fin (n+m)) R :=
  fun i j => if j.val<n then (X^j.val*p).coeff i.val
    else (X^(j.val-n)*q).coeff i.val

theorem polynomialSylvester_map (m n : ℕ) (p q : R[X]) (φ : R →+* S) :
    (polynomialSylvester m n p q).map φ = polynomialSylvester m n (p.map φ) (q.map φ) := by
  ext i j
  simp only [Matrix.map_apply,polynomialSylvester]
  split <;> rw [← coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]

theorem polynomialSylvester_mulVec (m n : ℕ) (p q : R[X]) (w : Fin (n+m) → R) (i : Fin (n+m)) :
    (polynomialSylvester m n p q *ᵥ w) i =
      (coefficientVectorPolynomial (fun j : Fin n=>w (j.castAdd m))*p+
       coefficientVectorPolynomial (fun j : Fin m=>w (j.natAdd n))*q).coeff i.val := by
  rw [Matrix.mulVec, dotProduct,Fin.sum_univ_add,coeff_add,
    coefficientVectorPolynomial_mul,coefficientVectorPolynomial_mul,finsetSum_coeff,finsetSum_coeff]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [coeff_C_mul]
    change (if j.val<n then (X^j.val*p).coeff i.val else _) * w (j.castAdd m) = _
    rw [ite_eq_left j.isLt,mul_comm]
  · apply Finset.sum_congr rfl
    intro j _
    rw [coeff_C_mul]
    change (if n+j.val<n then _ else (X^(n+j.val-n)*q).coeff i.val) * w (j.natAdd n) = _
    rw [ite_eq_right (by omega : ¬ n+j.val<n),Nat.add_sub_cancel_left,mul_comm]

theorem polynomialSylvester_vecMul_eval (m n : ℕ) (p q : R[X])
    (hp : p.natDegree≤m) (hq : q.natDegree≤n) (t : R) (j : Fin (n+m)) :
    ((fun i : Fin (n+m)=>t^i.val) ᵥ* polynomialSylvester m n p q) j =
      if j.val<n then t^j.val*p.eval t else t^(j.val-n)*q.eval t := by
  rw [Matrix.vecMul,dotProduct]
  by_cases h : j.val<n
  · rw [ite_eq_left h]
    have hd : (X^j.val*p).natDegree<n+m := by
      have hh := natDegree_mul_le_of_le (natDegree_pow_le_of_le j.val (natDegree_X_le (R:=R))) hp
      omega
    calc
      _ = (X^j.val*p).eval t := by
        rw [Polynomial.eval_eq_sum_range' hd t,← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        simp [polynomialSylvester,h,mul_comm]
      _ = _ := by simp
  · rw [ite_eq_right h]
    have hd : (X^(j.val-n)*q).natDegree<n+m := by
      have hh := natDegree_mul_le_of_le (natDegree_pow_le_of_le (j.val-n) (natDegree_X_le (R:=R))) hq
      omega
    calc
      _ = (X^(j.val-n)*q).eval t := by
        rw [Polynomial.eval_eq_sum_range' hd t,← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        simp [polynomialSylvester,h,mul_comm]
      _ = _ := by simp

end SelmerRank
