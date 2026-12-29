import SelmerRank.HigherPfaffianForm

/-! The signed Pfaffian vector and its polar form. The three identities
obtained from skew symmetry and the kernel relation control the
differential quadrics under changes of coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

def signedVector (M : Matrix (Fin 5) (Fin 5) F) (i : Fin 5) : F :=
  let a := i.succAbove 0
  let b := i.succAbove 1
  let c := i.succAbove 2
  let d := i.succAbove 3
  (-1)^i.val*(M a b*M c d-M a c*M b d+M a d*M b c)

def polarVector (M N : Matrix (Fin 5) (Fin 5) F) : Fin 5 → F :=
  signedVector (M + N) - signedVector M - signedVector N

theorem polar_add (M N L : Matrix (Fin 5) (Fin 5) F) (a : F) :
    polarVector M (N + a • L) = polarVector M N + a • polarVector M L := by
  funext i
  simp only [polarVector,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,signedVector,
    Matrix.add_apply,Matrix.smul_apply]
  ring

theorem polar_swap (M N : Matrix (Fin 5) (Fin 5) F) :
    polarVector M N = polarVector N M := by
  rw [polarVector,polarVector,add_comm M]
  abel

theorem signed_formula (M : Matrix (Fin 5) (Fin 5) F) :
    signedVector M = ![M 1 2*M 3 4-M 1 3*M 2 4+M 1 4*M 2 3,
      -(M 0 2*M 3 4-M 0 3*M 2 4+M 0 4*M 2 3),
      M 0 1*M 3 4-M 0 3*M 1 4+M 0 4*M 1 3,
      -(M 0 1*M 2 4-M 0 2*M 1 4+M 0 4*M 1 2),
      M 0 1*M 2 3-M 0 2*M 1 3+M 0 3*M 1 2] := by
  funext i
  fin_cases i <;> norm_num [signedVector,Fin.succAbove,Fin.castSucc,Fin.succ]

theorem signed_kernel [CharZero F] (M : Matrix (Fin 5) (Fin 5) F) (hM : M.transpose = -M) :
    M *ᵥ signedVector M = 0 := by
  have h (i j : Fin 5) : M j i = -M i j := congrFun (congrFun hM i) j
  have hd (i : Fin 5) : M i i = 0 := by
    apply (mul_eq_zero.mp (show (2:F)*M i i = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (h i i))).resolve_left
    norm_num
  rw [signed_formula]
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_five,hd,
    h 0 1,h 0 2,h 0 3,h 0 4,h 1 2,h 1 3,h 1 4,h 2 3,h 2 4,h 3 4] <;> ring


theorem polar_kernel [CharZero F] (M N : Matrix (Fin 5) (Fin 5) F)
    (hM : M.transpose = -M) (hN : N.transpose = -N) :
    M *ᵥ polarVector M N = -(N *ᵥ signedVector M) := by
  have h₁ := signed_kernel (M+N) (by rw [transpose_add,hM,hN,neg_add])
  have h₂ := signed_kernel (M-N) (by rw [transpose_sub,hM,hN,neg_sub]; abel)
  have h₃ : signedVector (M+N) = signedVector M + signedVector N + polarVector M N := by
    unfold polarVector
    abel
  have h₄ : signedVector (M-N) = signedVector M + signedVector N - polarVector M N := by
    funext i
    simp only [polarVector,signedVector,Pi.sub_apply,Pi.add_apply,Matrix.sub_apply,Matrix.add_apply]
    ring
  rw [h₃,add_mulVec,mulVec_add,mulVec_add,mulVec_add,mulVec_add,signed_kernel M hM,signed_kernel N hN] at h₁
  rw [h₄,sub_mulVec,mulVec_sub,mulVec_add,mulVec_sub,mulVec_add,signed_kernel M hM,signed_kernel N hN] at h₂
  funext i
  apply (mul_left_cancel₀ (by norm_num : (2:F) ≠ 0))
  have ha := congrFun h₁ i
  have hb := congrFun h₂ i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply,Pi.neg_apply] at ha hb ⊢
  linear_combination ha - hb

theorem polar_kernel_pair [CharZero F] (M N L : Matrix (Fin 5) (Fin 5) F)
    (hM : M.transpose = -M) (hN : N.transpose = -N) (hL : L.transpose = -L) :
    M *ᵥ polarVector N L + N *ᵥ polarVector M L + L *ᵥ polarVector M N = 0 := by
  have h := polar_kernel (M+N) L (by rw [transpose_add,hM,hN,neg_add]) hL
  have h₁ : polarVector (M+N) L = polarVector M L + polarVector N L := by
    rw [polar_swap,polar_swap M,polar_swap N]
    simpa using polar_add L M N 1
  have h₂ : signedVector (M+N) = signedVector M + signedVector N + polarVector M N := by
    unfold polarVector
    abel
  rw [h₁,h₂,add_mulVec,mulVec_add,mulVec_add,mulVec_add,mulVec_add,polar_kernel M L hM hL,
    polar_kernel N L hN hL] at h
  rw [← sub_eq_zero]
  linear_combination h

theorem polar_triple [CharZero F] (M A B C : Matrix (Fin 5) (Fin 5) F)
    (hM : M.transpose = -M) (hA : A.transpose = -A) (hB : B.transpose = -B) (hC : C.transpose = -C) :
    polarVector M A ⬝ᵥ (B *ᵥ polarVector M C) + polarVector M B ⬝ᵥ (A *ᵥ polarVector M C) =
      polarVector A B ⬝ᵥ (C *ᵥ signedVector M) := by
  have h := congrArg (· ⬝ᵥ polarVector M C) (polar_kernel_pair M A B hM hA hB)
  rw [add_dotProduct,add_dotProduct,zero_dotProduct] at h
  have hs (N : Matrix (Fin 5) (Fin 5) F) (hN : N.transpose = -N) (u v : Fin 5 → F) :
      (N *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ (N *ᵥ v)) := by
    rw [dotProduct_comm,dotProduct_mulVec,←transpose_transpose N,vecMul_transpose,
      transpose_transpose,hN,neg_mulVec,neg_dotProduct,dotProduct_comm]
  rw [hs M hM,hs A hA,hs B hB,polar_kernel M C hM hC,dotProduct_neg] at h
  linear_combination -h

end SelmerRank.HigherSiegel
