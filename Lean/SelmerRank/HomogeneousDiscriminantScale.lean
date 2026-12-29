import SelmerRank.HomogeneousDiscriminantSeries

set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem polynomialSylvester_C_mul (m n : ℕ) (p q : R[X]) (c : R) :
    polynomialSylvester m n (C c*p) (C c*q)=c • polynomialSylvester m n p q := by
  ext i j
  simp only [polynomialSylvester,Matrix.smul_apply,smul_eq_mul]
  split
  · rw [mul_left_comm,coeff_C_mul]
  · rw [mul_left_comm,coeff_C_mul]

namespace HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)

def scale (c : ℤ) (hc : c≠0) : HomogeneousDiscriminant n e where
  polynomial := MvPolynomial.C c*D.polynomial
  homogeneous := D.homogeneous.C_mul c
  direction := D.direction
  direction_zero := D.direction_zero
  leading_ne_zero := by rw [map_mul,MvPolynomial.eval_C]; exact mul_ne_zero hc D.leading_ne_zero
  base := D.base
  resultant_ne_zero := by
    dsimp only
    rw [map_mul,show mvPolynomialAffineLine D.direction (Fin.cons 0 D.base) (MvPolynomial.C c)=C c by
      simp [mvPolynomialAffineLine],derivative_mul,derivative_C,zero_mul,zero_add,polynomialSylvester_C_mul,
      Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) D.resultant_ne_zero

theorem scale_eval (c : ℤ) (hc : c≠0) (x : Fin (n+1)→R) :
    (D.scale c hc).eval x=(c:R)*D.eval x := by
  unfold eval poly scale
  rw [map_mul,MvPolynomial.map_C,map_mul,MvPolynomial.eval_C]
  rfl

end HomogeneousDiscriminant
end SelmerRank
