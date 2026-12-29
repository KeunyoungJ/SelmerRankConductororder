import SelmerRank.HigherPfaffianRowInvariant

/-! Work modulo the signed rows and those differential rows whose
three indices avoid the changed variable. This space consists of
linear combinations with constant coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

def fixedRows (j : Fin 5) : Set (Fin 15) :=
  {k | k.val < 5 ∨ ∃ b : Fin 10, k = Fin.natAdd 5 b ∧
    let z := pfaffianOmegaComplement b
    z.1 ≠ j ∧ z.2.1 ≠ j ∧ z.2.2.1 ≠ j}

def rowSpace (x : Fin 50 → F) (j : Fin 5) : Submodule F ((Fin 5 → F) → F) where
  carrier := {f | ∃ c : Fin 15 → F, (∀ k ∉ fixedRows j, c k = 0) ∧
    ∀ u : Fin 5 → F, f u = c ⬝ᵥ (pfaffianDiscriminantMatrix x *ᵥ quadraticVec u)}
  zero_mem' := ⟨0,fun _ _ => rfl,fun _ => by rw [zero_dotProduct]; rfl⟩
  add_mem' := by
    rintro f g ⟨a,ha,hfa⟩ ⟨b,hb,hgb⟩
    refine ⟨a+b,fun k hk => ?_,fun u => ?_⟩
    · rw [Pi.add_apply,ha k hk,hb k hk,add_zero]
    · rw [Pi.add_apply,hfa,hgb,add_dotProduct]
  smul_mem' := by
    rintro a f ⟨c,hc,hf⟩
    refine ⟨a • c,fun k hk => ?_,fun u => ?_⟩
    · rw [Pi.smul_apply,hc k hk,smul_zero]
    · rw [Pi.smul_apply,hf,smul_dotProduct]

theorem row_space_member (x : Fin 50 → F) (j : Fin 5) (k : Fin 15) (hk : k ∈ fixedRows j) :
    (fun u => (pfaffianDiscriminantMatrix x *ᵥ quadraticVec u) k) ∈ rowSpace x j := by
  refine ⟨Pi.single k 1,fun l hl => ?_,fun u => ?_⟩
  · have h : l ≠ k := fun he => hl (he.symm ▸ hk)
    simp [h]
  · rw [single_dotProduct,one_mul]

theorem row_space_signed (x : Fin 50 → F) (j i : Fin 5) :
    (fun u => signedVector (pfaffianForm x u) i) ∈ rowSpace x j := by
  have h := row_space_member x j (Fin.castAdd 10 i) (Or.inl i.isLt)
  simp_rw [signed_matrix_row] at h
  exact h

theorem row_space_omega (x : Fin 50 → F) (j : Fin 5) (k : Fin 10)
    (hk : let b := pfaffianOmegaComplement k
      b.1 ≠ j ∧ b.2.1 ≠ j ∧ b.2.2.1 ≠ j) :
    let b := pfaffianOmegaComplement k
    (fun u => omegaValue x u b.1 b.2.1 b.2.2.1) ∈ rowSpace x j := by
  intro b
  have h := row_space_member x j (Fin.natAdd 5 k) (Or.inr ⟨k,rfl,hk⟩)
  simp_rw [omega_matrix_row] at h
  have hn : (b.2.2.2 : F) ≠ 0 := by
    unfold b
    fin_cases k <;> simp [pfaffianOmegaComplement]
  have h' := (rowSpace x j).smul_mem ((b.2.2.2 : F)⁻¹) h
  simpa [b,Pi.smul_def,smul_eq_mul,inv_mul_cancel_left₀ hn] using h'


theorem row_space_swap (x : Fin 50 → F) (j a b c : Fin 5) :
    (fun u => omegaValue x u a b c) + (fun u => omegaValue x u c b a) ∈ rowSpace x j := by
  have he : (fun u => omegaValue x u a b c) + (fun u => omegaValue x u c b a) = 0 := by
    funext u
    rw [Pi.add_apply,Pi.zero_apply,omegaValue,omegaValue,dotProduct_mulVec,
      ←transpose_transpose (pfaffianCoordinateMatrices x b),vecMul_transpose,transpose_transpose,
      pfaffianCoordinateMatrices_skew,neg_mulVec,neg_dotProduct,dotProduct_comm,neg_add_cancel]
  rw [he]
  exact (rowSpace x j).zero_mem

theorem row_space_adjacent [CharZero F] (x : Fin 50 → F) (j a b c : Fin 5) :
    (fun u => omegaValue x u a b c) + (fun u => omegaValue x u b a c) ∈ rowSpace x j := by
  let A := pfaffianCoordinateMatrices x a
  let B := pfaffianCoordinateMatrices x b
  let C := pfaffianCoordinateMatrices x c
  have h : ∑ i, (polarVector A B ᵥ* C) i • (fun u => signedVector (pfaffianForm x u) i) ∈ rowSpace x j :=
    (rowSpace x j).sum_mem (fun i _ => (rowSpace x j).smul_mem _ (row_space_signed x j i))
  convert h using 1
  funext u
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [←dotProduct,←dotProduct_mulVec]
  exact polar_triple _ _ _ _ (coordinate_skew x u) (pfaffianCoordinateMatrices_skew x a)
    (pfaffianCoordinateMatrices_skew x b) (pfaffianCoordinateMatrices_skew x c)

theorem row_space_next [CharZero F] (x : Fin 50 → F) (j a b c : Fin 5) :
    (fun u => omegaValue x u a b c) + (fun u => omegaValue x u a c b) ∈ rowSpace x j := by
  have h₁ := row_space_swap x j a b c
  have h₂ := row_space_adjacent x j c b a
  have h₃ := row_space_swap x j b c a
  have h := (rowSpace x j).add_mem ((rowSpace x j).sub_mem h₁ h₂) h₃
  convert h using 1
  abel

theorem row_space_sorted (x : Fin 50 → F) (j a b c : Fin 5)
    (ha : a ≠ j) (hb : b ≠ j) (hc : c ≠ j) (h₁ : a < b) (h₂ : b < c) :
    (fun u => omegaValue x u a b c) ∈ rowSpace x j := by
  have he : ∃ k : Fin 10, let z := pfaffianOmegaComplement k
      z.1 = a ∧ z.2.1 = b ∧ z.2.2.1 = c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> first | decide | contradiction
  obtain ⟨k,hk⟩ := he
  have ho := row_space_omega x j k ⟨hk.1.trans_ne ha,hk.2.1.trans_ne hb,hk.2.2.trans_ne hc⟩
  simpa only [hk.1,hk.2.1,hk.2.2] using ho


theorem row_space_exchange (x : Fin 50 → F) (j : Fin 5) {f g : (Fin 5 → F) → F}
    (h : f+g ∈ rowSpace x j) (hg : g ∈ rowSpace x j) : f ∈ rowSpace x j := by
  simpa only [add_sub_cancel_right] using (rowSpace x j).sub_mem h hg

theorem row_space_all [CharZero F] (x : Fin 50 → F) (j a b c : Fin 5)
    (ha : a ≠ j) (hb : b ≠ j) (hc : c ≠ j) :
    (fun u => omegaValue x u a b c) ∈ rowSpace x j := by
  have hd (a b c : Fin 5) (h : a = b) : (fun u => omegaValue x u a b c) ∈ rowSpace x j := by
    subst b
    have he := (rowSpace x j).smul_mem (2:F)⁻¹ (row_space_adjacent x j a a c)
    simpa only [←two_smul F,inv_smul_smul₀ (by norm_num : (2:F) ≠ 0)] using he
  have h₁ (a b c : Fin 5) (ha : a ≠ j) (hb : b ≠ j) (hc : c ≠ j) (hab : a < b) (hbc : b < c) :=
    row_space_sorted x j a b c ha hb hc hab hbc
  have h₂ (a b c : Fin 5) (ha : a ≠ j) (hb : b ≠ j) (hc : c ≠ j) (hab : a < b) :
      (fun u => omegaValue x u a b c) ∈ rowSpace x j := by
    rcases lt_trichotomy b c with hbc|hbc|hbc
    · exact h₁ a b c ha hb hc hab hbc
    · exact row_space_exchange x j (row_space_swap x j a b c) (hd c b a hbc.symm)
    · apply row_space_exchange x j (row_space_next x j a b c)
      rcases lt_trichotomy a c with hac|hac|hac
      · exact h₁ a c b ha hc hb hac hbc
      · exact hd a c b hac
      · exact row_space_exchange x j (row_space_adjacent x j a c b)
          (h₁ c a b hc ha hb hac hab)
  rcases lt_trichotomy a b with hab|hab|hab
  · exact h₂ a b c ha hb hc hab
  · exact hd a b c hab
  · exact row_space_exchange x j (row_space_adjacent x j a b c) (h₂ b a c hb ha hc hab)

end SelmerRank.HigherSiegel
