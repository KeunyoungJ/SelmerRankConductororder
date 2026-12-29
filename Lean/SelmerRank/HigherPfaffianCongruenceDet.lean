import SelmerRank.HigherPfaffianCongruence
import SelmerRank.HigherPfaffianQuadraticRows

/-! The inverse transvection acts on the five signed Pfaffian rows.
The three matrix factors in a differential quadric cancel in pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F] [CharZero F]

theorem polar_congruence (M N : Matrix (Fin 5) (Fin 5) F)
    (hM : M.transpose = -M) (hN : N.transpose = -N) (i j : Fin 5) (hij : i ≠ j) (t : F) :
    let T := transvection i j t
    polarVector (T.transpose * M * T) (T.transpose * N * T) =
      transvection i j (-t) *ᵥ polarVector M N := by
  intro T
  unfold polarVector
  rw [←add_mul,←mul_add,signed_congruence _ (by rw [transpose_add,hM,hN,neg_add]) i j hij t,
    signed_congruence M hM i j hij t,signed_congruence N hN i j hij t,mulVec_sub,mulVec_sub]

theorem congruence_omega (x : Fin 50 → F) (i j : Fin 5) (hij : i ≠ j) (t : F)
    (u : Fin 5 → F) (a b c : Fin 5) :
    omegaValue (pfaffianVectorTransform x 1 (transvection i j t)) u a b c =
      omegaValue x u a b c := by
  let T := transvection i j t
  let U := transvection i j (-t)
  let y := pfaffianVectorTransform x 1 T
  have hM (v : Fin 5 → F) : pfaffianForm y v = T.transpose * pfaffianForm x v * T := by
    rw [show y = _ from rfl,pfaffian_form_transform,one_mulVec]
  have hN (k : Fin 5) : pfaffianCoordinateMatrices y k = T.transpose * pfaffianCoordinateMatrices x k * T := by
    rw [←coordinate_eval,hM,coordinate_eval]
  have hP (k : Fin 5) : polarVector (pfaffianForm y u) (pfaffianCoordinateMatrices y k) =
      U *ᵥ polarVector (pfaffianForm x u) (pfaffianCoordinateMatrices x k) := by
    rw [hM,hN]
    exact polar_congruence _ _ (coordinate_skew x u) (pfaffianCoordinateMatrices_skew x k) i j hij t
  have he : T * U = 1 := by
    rw [show T = _ from rfl,show U = _ from rfl,transvection_mul_transvection_same i j hij,add_neg_cancel,
      transvection_zero]
  change omegaValue y u a b c = _
  unfold omegaValue
  rw [hP,hP,hN,←mulVec_mulVec,←mulVec_mulVec,mulVec_mulVec _ T U,he,one_mulVec,
    dotProduct_mulVec,vecMul_transpose,mulVec_mulVec _ T U,he,one_mulVec]


theorem congruence_disc (x : Fin 50 → F) (i j : Fin 5) (hij : i ≠ j) (t : F) :
    pfaffianDiscriminant (pfaffianVectorTransform x 1 (transvection i j t)) =
      pfaffianDiscriminant x := by
  let T := transvection i j t
  let y := pfaffianVectorTransform x 1 T
  let U := transvection (Fin.castAdd 10 i) (Fin.castAdd 10 j) (-t)
  let A := pfaffianDiscriminantMatrix x
  have he : pfaffianDiscriminantMatrix y = U*A := by
    apply quadratic_vec_injective
    intro u
    unfold U
    rw [←mulVec_mulVec,transvection,add_mulVec,one_mulVec]
    funext k
    refine Fin.addCases (m:=5) (n:=10) (motive:=fun k =>
      (pfaffianDiscriminantMatrix y *ᵥ quadraticVec u) k =
        (A *ᵥ quadraticVec u + Matrix.single (Fin.castAdd 10 i) (Fin.castAdd 10 j) (-t)
          *ᵥ (A *ᵥ quadraticVec u)) k) ?_ ?_ k
    · intro a
      rw [signed_matrix_row,Pi.add_apply,show A = _ from rfl,signed_matrix_row,
        show y = _ from rfl,pfaffian_form_transform,one_mulVec,signed_congruence _
          (coordinate_skew x u) i j hij]
      rw [transvection,add_mulVec,one_mulVec,Pi.add_apply]
      rw [single_mulVec_eq,single_mulVec_eq,signed_matrix_row]
      have he : Fin.castAdd 10 a = Fin.castAdd 10 i ↔ a = i :=
        ⟨fun e => Fin.ext (congrArg (fun j : Fin 15 => j.val) e),fun e => by rw [e]⟩
      simp [Pi.single_apply,he]
    · intro a
      rw [omega_matrix_row,Pi.add_apply,show A = _ from rfl,omega_matrix_row,congruence_omega x i j hij t u]
      rw [single_mulVec_eq]
      have he : Fin.natAdd 5 a ≠ Fin.castAdd 10 i := fun e => by
        have h' := congrArg (fun j : Fin 15 => j.val) e
        simp only [Fin.val_natAdd,Fin.val_castAdd] at h'
        omega
      simp [he]
  change (pfaffianDiscriminantMatrix y).det = A.det
  rw [he,det_mul,det_transvection_of_ne (Fin.castAdd 10 i) (Fin.castAdd 10 j) (fun eq => hij (Fin.ext (congrArg (fun j : Fin 15 => j.val) eq))),one_mul]

end SelmerRank.HigherSiegel
