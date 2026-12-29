import SelmerRank.PfaffianDiscriminantFormulas

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MvPolynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianQuadraticExponent (k : Fin 15) : Fin 5→₀ℕ :=
  Finsupp.single (pfaffianQuadraticMonomial k).1 1 + Finsupp.single (pfaffianQuadraticMonomial k).2 1

theorem orderedQuadraticPolynomial_coeff (B : Fin 5→Fin 5→R) (k : Fin 15) :
    (orderedQuadraticPolynomial B).coeff (pfaffianQuadraticExponent k)=orderedQuadraticCoeff B k := by
  have ht (r s : Fin 5) : C (B r s)*X r*X s=
      MvPolynomial.monomial (Finsupp.single r 1+Finsupp.single s 1) (B r s) := by
    rw [MvPolynomial.X,MvPolynomial.X,MvPolynomial.C_apply,MvPolynomial.monomial_mul_monomial,MvPolynomial.monomial_mul_monomial]
    simp
  unfold orderedQuadraticPolynomial orderedQuadraticCoeff
  simp_rw [ht,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  fin_cases k <;> simp only [pfaffianQuadraticExponent,pfaffianQuadraticMonomial,Fin.sum_univ_succ]
  all_goals
    simp only [Finsupp.ext_iff,Finsupp.add_apply,Finsupp.single_apply,Fin.forall_fin_succ,Fin.forall_fin_zero]
    norm_num

/-- Every entry in the determinant matrix is the corresponding
quadratic monomial coefficient in Fisher's construction. -/
theorem pfaffianDiscriminantMatrix_actual_coeff (x : Fin 50→R) (i j : Fin 15) :
    pfaffianDiscriminantMatrix x i j=
      (if h : i.val<5 then pfaffianSignedPolynomial x ⟨i.val,h⟩
        else pfaffianOmegaPolynomial x ⟨i.val-5,by omega⟩).coeff (pfaffianQuadraticExponent j) := by
  unfold pfaffianDiscriminantMatrix
  split
  · rw [pfaffianSignedPolynomial_eq,orderedQuadraticPolynomial_coeff]
  · rw [pfaffianOmegaPolynomial_eq,orderedQuadraticPolynomial_coeff]

end SelmerRank
