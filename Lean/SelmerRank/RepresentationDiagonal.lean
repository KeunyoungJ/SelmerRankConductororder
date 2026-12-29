import SelmerRank.CuspWeightBounds
import SelmerRank.TernaryCubicAction
import SelmerRank.QuadricResolvent
import SelmerRank.AlternatingAction

set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank

variable {F : Type} [Field F]

theorem matrixLinearForms_diagonal {n : ℕ} (d : Fin n → F) (i : Fin n) :
    matrixLinearForms (Matrix.diagonal d) i = C (d i)*X i := by
  unfold matrixLinearForms
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · simp

/-- Every monomial coefficient under diagonal substitution is multiplied
by the corresponding product of diagonal entries. -/
theorem matrixSubstitution_diagonal_coeff {n : ℕ} (d : Fin n → F)
    (f : MvPolynomial (Fin n) F) (m : Fin n →₀ ℕ) :
    (matrixSubstitution (Matrix.diagonal d) f).coeff m =
      (∏ i ∈ m.support, (d i)^(m i))*f.coeff m := by
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    simp only [matrixSubstitution,bind₁_monomial,matrixLinearForms_diagonal,mul_pow,Finset.prod_mul_distrib,← map_pow,← map_prod]
    rw [← mul_assoc,prod_X_pow_eq_monomial,← map_mul,C_mul_monomial,coeff_monomial,coeff_monomial]
    split
    · rename_i h; subst u; ring
    · simp
  | add f g hf hg =>
    rw [map_add,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_add]
    change (matrixSubstitution (Matrix.diagonal d) f).coeff m+(matrixSubstitution (Matrix.diagonal d) g).coeff m =
      (∏ i ∈ m.support, d i^m i)*(f.coeff m+g.coeff m)
    rw [hf,hg,mul_add]

theorem TernaryCubic.transform_diagonal_coeff (f : TernaryCubic F)
    (d : Fin 3 → F) (hd : ∏ i, d i=1) (m : Fin 3 →₀ ℕ) :
    (f.transform (Matrix.diagonal d)).val.coeff m =
      (∏ i ∈ m.support, (d i)^(m i))*f.val.coeff m := by
  change (C (Matrix.diagonal d).det⁻¹*matrixSubstitution (Matrix.diagonal d) f.val).coeff m=_
  rw [Matrix.det_diagonal,hd,inv_one,C_1,one_mul]
  exact matrixSubstitution_diagonal_coeff d f.val m

theorem diagonal_congruence_entry {n : ℕ} (d : Fin n → F) (A : Matrix (Fin n) (Fin n) F)
    (i j : Fin n) :
    ((Matrix.diagonal d).transpose*A*Matrix.diagonal d) i j = d i*d j*A i j := by
  rw [Matrix.diagonal_transpose]
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

variable [CharZero F]

omit [CharZero F] in
theorem quadricPairTransform_diagonal (Q P : Matrix (Fin 4) (Fin 4) F)
    (d : Fin 2 → F) (e : Fin 4 → F) (i j : Fin 4) :
    (quadricPairTransform Q P (Matrix.diagonal d) (Matrix.diagonal e)).1 i j =
      d 0*e i*e j*Q i j ∧
    (quadricPairTransform Q P (Matrix.diagonal d) (Matrix.diagonal e)).2 i j =
      d 1*e i*e j*P i j := by
  constructor <;> simp [quadricPairTransform,Matrix.smul_apply,smul_eq_mul] <;> ring

omit [CharZero F] in
theorem alternatingLinearCombination_diagonal (A : Fin 5 → Matrix (Fin 5) (Fin 5) F)
    (d : Fin 5 → F) (i : Fin 5) :
    alternatingLinearCombination A (Matrix.diagonal d) i = d i • A i := by
  unfold alternatingLinearCombination
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · simp

omit [CharZero F] in
theorem AlternatingFive.transform_diagonal_entry (A : AlternatingFive F)
    (d e : Fin 5 → F) (i j k : Fin 5) :
    (A.transform (Matrix.diagonal e) (Matrix.diagonal d)).val i j k =
      d i*e j*e k*A.val i j k := by
  simp [transform,alternatingLinearCombination_diagonal,Matrix.smul_apply,smul_eq_mul]
  ring

end SelmerRank
