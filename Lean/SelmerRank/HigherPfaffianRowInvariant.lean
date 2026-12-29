import SelmerRank.HigherPfaffianQuadraticRows

/-! Adding combinations of a fixed subset of rows to the other rows
preserves the determinant. The same criterion can be tested on all
quadratic monomial vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

theorem row_subset_det {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Set ι) (A B : Matrix ι ι F)
    (h : ∀ i ∈ S, B i = A i)
    (he : ∀ i ∉ S, ∃ c : ι → F, (∀ j ∉ S, c j = 0) ∧
      B i = A i + ∑ j, c j • A j) :
    B.det = A.det := by
  let M (T : Finset ι) : Matrix ι ι F := fun i => if i ∈ T then B i else A i
  have hm (T : Finset ι) : (M T).det = A.det := by
    induction T using Finset.induction_on with
    | empty => simp [M]
    | insert i T hi ih =>
      have hb : M (insert i T) = (M T).updateRow i (B i) := by
        ext j k
        by_cases hj : j = i
        · subst j; rw [updateRow_self]; simp [M]
        · rw [updateRow_ne hj]; simp [M,hj]
      rw [hb]
      by_cases hS : i ∈ S
      · rw [h i hS,show A i = M T i by simp [M,hi],updateRow_eq_self]
        exact ih
      obtain ⟨c,hc,hc'⟩ := he i hS
      have hr : ∑ j, c j • A j = ∑ j, c j • M T j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ S
        · simp [M,h j hj]
        · rw [hc j hj,zero_smul,zero_smul]
      rw [hc',hr,show A i = M T i by simp [M,hi],det_updateRow_add,updateRow_eq_self,
        det_updateRow_sum,hc i hS,zero_smul,add_zero,ih]
  simpa [M] using hm Finset.univ

theorem quadratic_row_det (S : Set (Fin 15)) (A B : Matrix (Fin 15) (Fin 15) F)
    (h : ∀ i ∈ S, ∀ u : Fin 5 → F, (B *ᵥ quadraticVec u) i = (A *ᵥ quadraticVec u) i)
    (he : ∀ i ∉ S, ∃ c : Fin 15 → F, (∀ j ∉ S, c j = 0) ∧
      ∀ u : Fin 5 → F, (B *ᵥ quadraticVec u) i = (A *ᵥ quadraticVec u) i + c ⬝ᵥ (A *ᵥ quadraticVec u)) :
    B.det = A.det := by
  apply row_subset_det S
  · intro i hi
    exact sub_eq_zero.mp (quadratic_vec_span _ (fun u => by rw [sub_dotProduct,sub_eq_zero]; exact h i hi u))
  · intro i hi
    obtain ⟨c,hc,hc'⟩ := he i hi
    refine ⟨c,hc,sub_eq_zero.mp (quadratic_vec_span _ (fun u => ?_))⟩
    rw [sub_dotProduct,sub_eq_zero,add_dotProduct,sum_dotProduct]
    simp only [smul_dotProduct,smul_eq_mul]
    exact hc' u

end SelmerRank.HigherSiegel
