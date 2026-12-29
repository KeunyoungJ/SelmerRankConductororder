import SelmerRank.HigherPfaffianNodePrime
import SelmerRank.HigherPfaffianQuadraticAction
import SelmerRank.HigherPfaffianCongruenceDet
import SelmerRank.HigherPfaffianDiagonal
import SelmerRank.HigherPfaffianTraceSpan

/-! A marked singular point remains in the quadratic kernel under changes of basis. A singular right factor is also allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

variable [CharZero F]

theorem node_right_kernel (H : M) (x : Fin 50 → F) (u : N → F)
    (hu : pfaffianDiscriminantMatrix x *ᵥ quadraticVec u = 0) :
    pfaffianDiscriminantMatrix (pfaffianVectorTransform x 1 H) *ᵥ quadraticVec u = 0 := by
  let P (A : M) := ∀ y : Fin 50 → F, pfaffianDiscriminantMatrix y *ᵥ quadraticVec u = 0 →
    pfaffianDiscriminantMatrix (pfaffianVectorTransform y 1 A) *ᵥ quadraticVec u = 0
  have h : P H := by
    apply Matrix.diagonal_transvection_induction P H
    · intro d _ y hy
      rw [← diagonal_one,diagonal_disc_matrix,
        show diagonal (diagonalColumnFactor (fun _ : N => (1:F))) = 1 by rw [← diagonal_one]; congr 1; funext j; simp [diagonalColumnFactor],
        mul_one,← mulVec_mulVec,hy,mulVec_zero]
    · intro t y hy
      funext k
      refine Fin.addCases (m:=5) (n:=10) (motive:=fun k =>
        (pfaffianDiscriminantMatrix (pfaffianVectorTransform y 1 t.toMatrix) *ᵥ quadraticVec u) k = 0) ?_ ?_ k
      · intro a
        have hs : signedVector (pfaffianForm y u) = 0 :=
          funext fun i => (signed_matrix_row y u i).symm.trans (congrFun hy _)
        rw [signed_matrix_row, pfaffian_form_transform,one_mulVec, TransvectionStruct.toMatrix,
          signed_congruence _ (coordinate_skew y u) t.i t.j t.hij,hs,mulVec_zero]
        rfl
      · intro a
        rw [omega_matrix_row,TransvectionStruct.toMatrix,congruence_omega y t.i t.j t.hij,
          ← omega_matrix_row]
        exact congrFun hy _
    · intro A B hA hB y hy
      have he := hB _ (hA y hy)
      rw [pfaffianVectorTransform_mul, one_mul] at he
      exact he
  exact h x hu

omit [CharZero F] in
theorem node_marked_signed (A : M) (h : ∀ i j, A i j = 0 ∨ i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3) :
    signedVector A = 0 := by
  have hz (i j : N) (hi : i ≠ 3 ∨ j ≠ 4) (hj : i ≠ 4 ∨ j ≠ 3) : A i j = 0 :=
    (h i j).resolve_right (by grind)
  funext i
  fin_cases i <;> norm_num [signedVector] <;> simp [hz]


omit [CharZero F] in
theorem node_marked_polar (A B : M) (h : ∀ i j, A i j = 0 ∨ i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3)
    (hb : B 0 1 = 0) :
    polarVector A B 2 = 0 ∧ polarVector A B 3 = 0 ∧ polarVector A B 4 = 0 := by
  have hz (i j : N) (hi : i ≠ 3 ∨ j ≠ 4) (hj : i ≠ 4 ∨ j ≠ 3) : A i j = 0 :=
    (h i j).resolve_right (by grind)
  norm_num [polarVector,signedVector,Matrix.add_apply,Fin.succAbove]
  simp [hz,hb]

omit [CharZero F] in
theorem node_marked_kernel (x : Fin 50 → F) (u : N → F)
    (h : ∀ i j, pfaffianForm x u i j = 0 ∨ i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3)
    (hb : ∀ i, pfaffianCoordinateMatrices x i 0 1 = 0) :
    pfaffianDiscriminantMatrix x *ᵥ quadraticVec u = 0 := by
  funext k
  refine Fin.addCases (m:=5) (n:=10) (motive:=fun k =>
    (pfaffianDiscriminantMatrix x *ᵥ quadraticVec u) k = 0) ?_ ?_ k
  · intro i
    rw [signed_matrix_row,node_marked_signed _ h]
    rfl
  · intro i
    rw [omega_matrix_row]
    let v (a : N) := polarVector (pfaffianForm x u) (pfaffianCoordinateMatrices x a)
    have hv (a : N) : v a 2 = 0 ∧ v a 3 = 0 ∧ v a 4 = 0 :=
      node_marked_polar _ _ h (hb a)
    have he (a b c : N) : omegaValue x u a b c = 0 := by
      change v a ⬝ᵥ (pfaffianCoordinateMatrices x b *ᵥ v c) = 0
      have hb' := hb b
      simp [dotProduct,mulVec,Fin.sum_univ_five,(hv a).1,(hv a).2.1,(hv a).2.2,
        (hv c).1,(hv c).2.1,(hv c).2.2,pfaffianCoordinateMatrices] at hb' ⊢
      rw [hb']
      simp
    rw [he,mul_zero]


theorem node_source_kernel (x : Fin 50 → F) (hx : ∀ i ∈ nodeForbidden, x i = 0)
    (g h : M) (u : N → F) (t : F) (hu : g *ᵥ u = t • Pi.single 0 1) :
    pfaffianDiscriminantMatrix (pfaffianVectorTransform x g h) *ᵥ quadraticVec u = 0 := by
  rw [← mul_one g,← one_mul h,← pfaffianVectorTransform_mul]
  apply node_right_kernel
  apply node_marked_kernel
  · rw [pfaffian_form_transform,transpose_one,one_mul,mul_one,hu]
    have he : pfaffianForm x (t • Pi.single 0 1) = t • pfaffianCoordinateMatrices x 0 := by
      simp [pfaffianForm,pfaffianEvaluation,pfaffianCoordinateModel,Pi.single_apply,mul_ite,ite_smul]
    rw [he]
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pfaffianCoordinateMatrices,pfaffianCoordinateEntry,
        hx 0 (by decide),hx 1 (by decide),hx 2 (by decide),hx 3 (by decide),hx 4 (by decide),
        hx 5 (by decide),hx 6 (by decide),hx 7 (by decide),hx 8 (by decide)]
  · intro i
    rw [trace_span_entry]
    apply Finset.sum_eq_zero
    intro j _
    rw [show pfaffianCoordinateMatrices x j 0 1 = 0 by
      fin_cases j <;> exact hx _ (by decide),mul_zero]

end SelmerRank.HigherRecord
