import SelmerRank.HomogeneousLineDegree

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Polynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R ι : Type} [CommRing R]

theorem homogeneousLine_monomial (d : ι→₀ℕ) (c : R) :
    mvPolynomialAffineLine (MvPolynomial.X : ι→MvPolynomial ι R) 0
      (MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial d c))=
        Polynomial.C (MvPolynomial.monomial d c)*Polynomial.X^d.degree := by
  rw [MvPolynomial.map_monomial,mvPolynomialAffineLine,MvPolynomial.eval₂Hom_monomial]
  simp only [Pi.zero_apply,map_zero,add_zero,mul_pow,Finsupp.prod,Finset.prod_mul_distrib,
    ← map_pow,← map_prod,Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc,← map_mul,MvPolynomial.monomial_eq]
  rfl

theorem homogeneousLine_coeff (P : MvPolynomial ι R) (e : ℕ) :
    (mvPolynomialAffineLine (MvPolynomial.X : ι→MvPolynomial ι R) 0
      (MvPolynomial.map MvPolynomial.C P)).coeff e=MvPolynomial.homogeneousComponent e P := by
  nth_rw 1 [MvPolynomial.as_sum P]
  rw [map_sum,map_sum,Polynomial.finsetSum_coeff,MvPolynomial.homogeneousComponent_apply]
  simp only [homogeneousLine_monomial,Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  split <;> simp_all [eq_comm]

theorem homogeneous_of_full_line_top (P : MvPolynomial ι R) (e : ℕ)
    (h : (mvPolynomialAffineLine (MvPolynomial.X : ι→MvPolynomial ι R) 0
      (MvPolynomial.map MvPolynomial.C P)).coeff e=P) : P.IsHomogeneous e := by
  rw [homogeneousLine_coeff] at h
  rw [← h]
  exact MvPolynomial.homogeneousComponent_isHomogeneous e P

end SelmerRank
