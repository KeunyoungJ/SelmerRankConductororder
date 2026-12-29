import SelmerRank.PfaffianForbiddenData

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

theorem lastPfaffianPattern_from_table (A : AlternatingFive F)
    (h : PfaffianForbiddenPattern A 12) : LastPfaffianPattern A := by
  intro a i j hij
  fin_cases a <;> fin_cases i <;> fin_cases j <;> first
    | exact h 0 (by decide) | exact h 1 (by decide) | exact h 2 (by decide)
    | exact h 3 (by decide) | exact h 4 (by decide) | exact h 5 (by decide)
    | exact h 6 (by decide) | exact h 7 (by decide) | exact h 10 (by decide)
    | exact h 11 (by decide) | exact h 12 (by decide) | exact h 13 (by decide)
    | exact h 14 (by decide) | exact h 15 (by decide) | exact h 20 (by decide)
    | exact h 21 (by decide) | exact h 22 (by decide) | exact h 24 (by decide)
    | exact h 30 (by decide) | exact h 31 (by decide)
    | exact (False.elim (by revert hij; decide))

theorem lastPfaffianEntry01 (A : AlternatingFive F) (h : LastPfaffianPattern A) (t : PfaffianCoordinates F) :
    pfaffianEvaluation A t 0 1=t 4*A.val 4 0 1 := by
  simp [pfaffianEvaluation,Matrix.sum_apply,Fin.sum_univ_succ,smul_eq_mul,
    h 0 0 1 (by decide),h 1 0 1 (by decide),h 2 0 1 (by decide),h 3 0 1 (by decide)]

theorem lastPfaffianEntry02 (A : AlternatingFive F) (h : LastPfaffianPattern A) (t : PfaffianCoordinates F) :
    pfaffianEvaluation A t 0 2=t 4*A.val 4 0 2 := by
  simp [pfaffianEvaluation,Matrix.sum_apply,Fin.sum_univ_succ,smul_eq_mul,
    h 0 0 2 (by decide),h 1 0 2 (by decide),h 2 0 2 (by decide),h 3 0 2 (by decide)]

theorem lastPfaffianEntry03 (A : AlternatingFive F) (h : LastPfaffianPattern A) (t : PfaffianCoordinates F) :
    pfaffianEvaluation A t 0 3=t 3*A.val 3 0 3+t 4*A.val 4 0 3 := by
  simp [pfaffianEvaluation,Matrix.sum_apply,Fin.sum_univ_succ,smul_eq_mul,
    h 0 0 3 (by decide),h 1 0 3 (by decide),h 2 0 3 (by decide)]

theorem lastPfaffianEntry04 (A : AlternatingFive F) (h : LastPfaffianPattern A) (t : PfaffianCoordinates F) :
    pfaffianEvaluation A t 0 4=t 2*A.val 2 0 4+t 3*A.val 3 0 4+t 4*A.val 4 0 4 := by
  simp [pfaffianEvaluation,Matrix.sum_apply,Fin.sum_univ_succ,smul_eq_mul,
    h 0 0 4 (by decide),h 1 0 4 (by decide),add_assoc]

theorem lastPfaffianEntry12 (A : AlternatingFive F) (h : LastPfaffianPattern A) (t : PfaffianCoordinates F) :
    pfaffianEvaluation A t 1 2=t 3*A.val 3 1 2+t 4*A.val 4 1 2 := by
  simp [pfaffianEvaluation,Matrix.sum_apply,Fin.sum_univ_succ,smul_eq_mul,
    h 0 1 2 (by decide),h 1 1 2 (by decide),h 2 1 2 (by decide)]

theorem lastPfaffianEntry13 (A : AlternatingFive F) (h : LastPfaffianPattern A) (t : PfaffianCoordinates F) :
    pfaffianEvaluation A t 1 3=t 2*A.val 2 1 3+t 3*A.val 3 1 3+t 4*A.val 4 1 3 := by
  simp [pfaffianEvaluation,Matrix.sum_apply,Fin.sum_univ_succ,smul_eq_mul,
    h 0 1 3 (by decide),h 1 1 3 (by decide),add_assoc]

theorem lastPfaffianEntry14 (A : AlternatingFive F) (h : LastPfaffianPattern A) (t : PfaffianCoordinates F) :
    pfaffianEvaluation A t 1 4=t 1*A.val 1 1 4+t 2*A.val 2 1 4+t 3*A.val 3 1 4+t 4*A.val 4 1 4 := by
  simp [pfaffianEvaluation,Matrix.sum_apply,Fin.sum_univ_succ,smul_eq_mul,
    h 0 1 4 (by decide),add_assoc]

theorem lastPfaffianEntry23 (A : AlternatingFive F) (h : LastPfaffianPattern A) (t : PfaffianCoordinates F) :
    pfaffianEvaluation A t 2 3=t 1*A.val 1 2 3+t 2*A.val 2 2 3+t 3*A.val 3 2 3+t 4*A.val 4 2 3 := by
  simp [pfaffianEvaluation,Matrix.sum_apply,Fin.sum_univ_succ,smul_eq_mul,
    h 0 2 3 (by decide),add_assoc]

end SelmerRank
