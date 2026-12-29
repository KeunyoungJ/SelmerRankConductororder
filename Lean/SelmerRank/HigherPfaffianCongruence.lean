import SelmerRank.HigherPfaffianPolar

/-! On a congruence transvection the signed Pfaffian column changes
by the inverse elementary matrix. This also transports its polar form. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

theorem transvection_congruence (M : Matrix (Fin 5) (Fin 5) F) (i j : Fin 5) (t : F) (a b : Fin 5) :
    let T := transvection i j t
    (T.transpose * M * T) a b =
      M a b + (if a = j then t*M i b else 0) + (if b = j then t*M a i else 0) +
        (if a = j ∧ b = j then t^2*M i i else 0) := by
  intro T
  have h : T.transpose = transvection j i t := by
    ext k l
    simp [T,transvection,single_apply,one_apply,eq_comm,and_comm]
  rw [h]
  by_cases ha : a = j
  · subst a
    by_cases hb : b = j
    · subst b
      rw [mul_transvection_apply_same,transvection_mul_apply_same,transvection_mul_apply_same]
      simp
      ring
    · rw [mul_transvection_apply_of_ne _ _ _ _ hb,transvection_mul_apply_same]
      simp [hb]
  · by_cases hb : b = j
    · subst b
      rw [mul_transvection_apply_same,transvection_mul_apply_of_ne _ _ _ _ ha,
        transvection_mul_apply_of_ne _ _ _ _ ha]
      simp [ha]
    · rw [mul_transvection_apply_of_ne _ _ _ _ hb,transvection_mul_apply_of_ne _ _ _ _ ha]
      simp [ha,hb]

theorem signed_congruence [CharZero F] (M : Matrix (Fin 5) (Fin 5) F)
    (hM : M.transpose = -M) (i j : Fin 5) (hij : i ≠ j) (t : F) :
    let T := transvection i j t
    signedVector (T.transpose * M * T) = transvection i j (-t) *ᵥ signedVector M := by
  intro T
  have h (a b : Fin 5) : M b a = -M a b := congrFun (congrFun hM a) b
  have hd (a : Fin 5) : M a a = 0 := by
    apply (mul_eq_zero.mp (show (2:F)*M a a = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (h a a))).resolve_left
    norm_num
  rw [signed_formula,signed_formula]
  funext k
  simp only [T,transvection_congruence]
  rw [transvection,add_mulVec,one_mulVec]
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals fin_cases k <;> norm_num [mulVec,dotProduct,Fin.sum_univ_five,single_apply,hd,h 0 1,h 0 2,h 0 3,h 0 4,h 1 2,h 1 3,h 1 4,h 2 3,h 2 4,h 3 4] <;> ring

end SelmerRank.HigherSiegel
