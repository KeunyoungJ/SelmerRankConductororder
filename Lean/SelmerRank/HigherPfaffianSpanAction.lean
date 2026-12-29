import SelmerRank.HigherPfaffianSpanRows
import SelmerRank.HigherPfaffianQuadraticAction

/-! A span transvection acts on the quadratic columns and changes
the differential rows by combinations of rows avoiding its source
index, together with signed Pfaffian rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F] [CharZero F]

theorem span_form (x : Fin 50 → F) (i j : Fin 5) (t : F) (u : Fin 5 → F) :
    pfaffianForm (pfaffianVectorTransform x (transvection i j t) 1) u =
      pfaffianForm x (transvection i j t *ᵥ u) := by
  rw [pfaffian_form_transform,transpose_one,one_mul,mul_one]

theorem span_coeff (x : Fin 50 → F) (i j : Fin 5) (t : F) (a : Fin 5) :
    pfaffianCoordinateMatrices (pfaffianVectorTransform x (transvection i j t) 1) a =
      pfaffianCoordinateMatrices x a + (if a = j then t else 0) • pfaffianCoordinateMatrices x i := by
  rw [←coordinate_eval,span_form,transvection,add_mulVec,one_mulVec,single_mulVec_eq]
  unfold pfaffianForm pfaffianEvaluation pfaffianCoordinateModel
  by_cases h : a = j
  · subst a; simp [add_smul,Finset.sum_add_distrib,Pi.single_apply]
  · simp [h,Ne.symm h,Pi.single_apply]

theorem span_omega (x : Fin 50 → F) (i j : Fin 5) (t : F) (u : Fin 5 → F) (a b c : Fin 5) :
    let v := transvection i j t *ᵥ u
    let y := pfaffianVectorTransform x (transvection i j t) 1
    let A := if a = j then t else 0
    let B := if b = j then t else 0
    let C := if c = j then t else 0
    omegaValue y u a b c =
      omegaValue x v a b c + A * omegaValue x v i b c +
        B * omegaValue x v a i c + C * omegaValue x v a b i +
        A*B * omegaValue x v i i c + A*C * omegaValue x v i b i +
        B*C * omegaValue x v a i i + A*B*C * omegaValue x v i i i := by
  intro v y A B C
  unfold omegaValue y
  rw [span_form,span_coeff,span_coeff,span_coeff,polar_add,polar_add]
  simp only [add_mulVec,mulVec_add,smul_mulVec,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  dsimp only [v,A,B,C]
  ring


theorem span_row_difference (x : Fin 50 → F) (i j : Fin 5) (hij : i ≠ j) (t : F)
    (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ f ∈ rowSpace x j, ∀ u : Fin 5 → F,
      omegaValue (pfaffianVectorTransform x (transvection i j t) 1) u a b c =
        omegaValue x (transvection i j t *ᵥ u) a b c + f (transvection i j t *ᵥ u) := by
  by_cases ha : a = j
  · subst a
    refine ⟨_,(rowSpace x j).smul_mem t (row_space_all x j i b c hij hab.symm hac.symm),fun u => ?_⟩
    rw [span_omega]
    simp [hab.symm,hac.symm]
  by_cases hb : b = j
  · subst b
    refine ⟨_,(rowSpace x j).smul_mem t (row_space_all x j a i c ha hij hbc.symm),fun u => ?_⟩
    rw [span_omega]
    simp [ha,hbc.symm]
  by_cases hc : c = j
  · subst c
    refine ⟨_,(rowSpace x j).smul_mem t (row_space_all x j a b i ha hb hij),fun u => ?_⟩
    rw [span_omega]
    simp [ha,hb]
  · refine ⟨0,(rowSpace x j).zero_mem,fun u => ?_⟩
    rw [span_omega]
    simp [ha,hb,hc]


theorem span_fixed (x : Fin 50 → F) (i j : Fin 5) (t : F) (u : Fin 5 → F)
    (k : Fin 15) (hk : k ∈ fixedRows j) :
    (pfaffianDiscriminantMatrix (pfaffianVectorTransform x (transvection i j t) 1) *ᵥ quadraticVec u) k =
      (pfaffianDiscriminantMatrix x *ᵥ quadraticVec (transvection i j t *ᵥ u)) k := by
  rcases hk with hk|⟨l,rfl,h₁,h₂,h₃⟩
  · let l : Fin 5 := ⟨k.val,hk⟩
    have he : k = Fin.castAdd 10 l := rfl
    rw [he,signed_matrix_row,signed_matrix_row,span_form]
  · rw [omega_matrix_row,omega_matrix_row,span_omega]
    simp [h₁,h₂,h₃]

theorem complement_distinct (k : Fin 10) :
    let b := pfaffianOmegaComplement k
    b.1 ≠ b.2.1 ∧ b.1 ≠ b.2.2.1 ∧ b.2.1 ≠ b.2.2.1 := by
  fin_cases k <;> decide

theorem span_disc (x : Fin 50 → F) (i j : Fin 5) (hij : i ≠ j) (t : F) :
    pfaffianDiscriminant (pfaffianVectorTransform x (transvection i j t) 1) =
      pfaffianDiscriminant x := by
  let T := transvection i j t
  let A := pfaffianDiscriminantMatrix x
  let B := pfaffianDiscriminantMatrix (pfaffianVectorTransform x T 1)
  change B.det = A.det
  have he : (A * quadraticMatrix T).det = A.det := by
    rw [det_mul,quadratic_transvection_det i j hij,mul_one]
  rw [←he]
  apply quadratic_row_det (fixedRows j)
  · intro k hk u
    rw [←mulVec_mulVec,quadratic_matrix_apply]
    exact span_fixed x i j t u k hk
  · intro k hk
    have hn : ¬ k.val < 5 := fun h => hk (Or.inl h)
    let l : Fin 10 := ⟨k.val-5,by omega⟩
    have hl : k = Fin.natAdd 5 l := Fin.ext (by dsimp [l]; omega)
    let b := pfaffianOmegaComplement l
    have hd := complement_distinct l
    obtain ⟨f,hf,hf'⟩ := span_row_difference x i j hij t b.1 b.2.1 b.2.2.1 hd.1 hd.2.1 hd.2.2
    obtain ⟨c,hc,hc'⟩ := (rowSpace x j).smul_mem (b.2.2.2:F) hf
    refine ⟨c,hc,fun u => ?_⟩
    rw [←mulVec_mulVec,quadratic_matrix_apply,←hc',hl]
    dsimp only [A,B,T]
    rw [omega_matrix_row,omega_matrix_row,hf',Pi.smul_apply,smul_eq_mul,mul_add]

end SelmerRank.HigherSiegel
