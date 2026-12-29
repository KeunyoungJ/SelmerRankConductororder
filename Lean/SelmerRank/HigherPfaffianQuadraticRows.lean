import SelmerRank.HigherPfaffianPolar

/-! Read the discriminant matrix on the quadratic monomial vector,
using the signed Pfaffians and the polar expression for the ten
differential quadrics. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

def quadraticVec (u : Fin 5 → F) (i : Fin 15) :=
  u (pfaffianQuadraticMonomial i).1 * u (pfaffianQuadraticMonomial i).2

theorem quadratic_row (B : Fin 5 → Fin 5 → F) (u : Fin 5 → F) :
    orderedQuadraticCoeff B ⬝ᵥ quadraticVec u =
      ∑ i, ∑ j, B i j * (u i * u j) := by
  simp only [dotProduct,Fin.sum_univ_succ,quadraticVec,orderedQuadraticCoeff,
    pfaffianQuadraticMonomial]
  norm_num
  ring

theorem signed_row (x : Fin 50 → F) (u : Fin 5 → F) (i : Fin 5) :
    orderedQuadraticCoeff (pfaffianOrderedCoefficient x i) ⬝ᵥ quadraticVec u =
      signedVector (pfaffianForm x u) i := by
  rw [quadratic_row]
  unfold pfaffianForm pfaffianEvaluation pfaffianCoordinateModel signedVector pfaffianOrderedCoefficient
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem polar_row (x : Fin 50 → F) (u : Fin 5 → F) (i k : Fin 5) :
    polarVector (pfaffianForm x u) (pfaffianCoordinateMatrices x k) i =
      ∑ r, pfaffianDerivativeCoefficient x i k r * u r := by
  unfold polarVector pfaffianForm pfaffianEvaluation pfaffianCoordinateModel signedVector
    pfaffianDerivativeCoefficient pfaffianOrderedCoefficient
  simp only [Pi.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
  have ht (a b c d e f g h m n r s z : F) :
      z*((a+b)*(c+d)-(e+f)*(g+h)+(m+n)*(r+s))-z*(a*c-e*g+m*r)-z*(b*d-f*h+n*s) =
      z*(a*d+b*c-e*h-f*g+m*s+n*r) := by ring
  rw [ht]
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring


def omegaValue (x : Fin 50 → F) (u : Fin 5 → F) (a b c : Fin 5) :=
  polarVector (pfaffianForm x u) (pfaffianCoordinateMatrices x a) ⬝ᵥ
    (pfaffianCoordinateMatrices x b *ᵥ polarVector (pfaffianForm x u) (pfaffianCoordinateMatrices x c))

theorem omega_row (x : Fin 50 → F) (u : Fin 5 → F) (i : Fin 10) :
    let b := pfaffianOmegaComplement i
    orderedQuadraticCoeff (pfaffianOmegaOrderedCoefficient x i) ⬝ᵥ quadraticVec u =
      (b.2.2.2:F) * omegaValue x u b.1 b.2.1 b.2.2.1 := by
  intro b
  rw [quadratic_row]
  simp only [omegaValue,mulVec,dotProduct,pfaffianOmegaOrderedCoefficient,polar_row,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [sum_four_reorder]
  apply Finset.sum_congr rfl
  intro i' _
  apply Finset.sum_congr rfl
  intro j' _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem quadratic_vec_span (c : Fin 15 → F)
    (h : ∀ u : Fin 5 → F, c ⬝ᵥ quadraticVec u = 0) : c = 0 := by
  have h₀ := h ![1,0,0,0,0]
  have h₁ := h ![0,1,0,0,0]
  have h₂ := h ![0,0,1,0,0]
  have h₃ := h ![0,0,0,1,0]
  have h₄ := h ![0,0,0,0,1]
  have h₅ := h ![1,1,0,0,0]
  have h₆ := h ![1,0,1,0,0]
  have h₇ := h ![1,0,0,1,0]
  have h₈ := h ![1,0,0,0,1]
  have h₉ := h ![0,1,1,0,0]
  have h₁₀ := h ![0,1,0,1,0]
  have h₁₁ := h ![0,1,0,0,1]
  have h₁₂ := h ![0,0,1,1,0]
  have h₁₃ := h ![0,0,1,0,1]
  have h₁₄ := h ![0,0,0,1,1]
  norm_num [dotProduct,Fin.sum_univ_succ,quadraticVec,pfaffianQuadraticMonomial] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
  funext i
  fin_cases i <;> simp_all

theorem quadratic_vec_injective (A B : Matrix (Fin 15) (Fin 15) F)
    (h : ∀ u : Fin 5 → F, A *ᵥ quadraticVec u = B *ᵥ quadraticVec u) : A = B := by
  ext i j
  have he : A i - B i = 0 := quadratic_vec_span _ (fun u => by
    rw [sub_dotProduct,sub_eq_zero]
    exact congrFun (h u) i)
  exact congrFun (sub_eq_zero.mp he) j


theorem signed_matrix_row (x : Fin 50 → F) (u : Fin 5 → F) (i : Fin 5) :
    (pfaffianDiscriminantMatrix x *ᵥ quadraticVec u) (Fin.castAdd 10 i) =
      signedVector (pfaffianForm x u) i := by
  rw [mulVec,show pfaffianDiscriminantMatrix x (Fin.castAdd 10 i) =
      orderedQuadraticCoeff (pfaffianOrderedCoefficient x i) from funext fun _ => dite_eq_left i.isLt]
  exact signed_row x u i

theorem omega_matrix_row (x : Fin 50 → F) (u : Fin 5 → F) (i : Fin 10) :
    let b := pfaffianOmegaComplement i
    (pfaffianDiscriminantMatrix x *ᵥ quadraticVec u) (Fin.natAdd 5 i) =
      (b.2.2.2:F) * omegaValue x u b.1 b.2.1 b.2.2.1 := by
  intro b
  rw [mulVec,show pfaffianDiscriminantMatrix x (Fin.natAdd 5 i) =
      orderedQuadraticCoeff (pfaffianOmegaOrderedCoefficient x i) from funext fun _ => by simp [pfaffianDiscriminantMatrix]]
  exact omega_row x u i

theorem coordinate_eval (x : Fin 50 → F) (i : Fin 5) :
    pfaffianForm x (Pi.single i 1) = pfaffianCoordinateMatrices x i := by
  simp [pfaffianForm,pfaffianEvaluation,pfaffianCoordinateModel]

theorem coordinate_skew (x : Fin 50 → F) (u : Fin 5 → F) :
    (pfaffianForm x u).transpose = -pfaffianForm x u := by
  simp [pfaffianForm,pfaffianEvaluation,pfaffianCoordinateModel,transpose_sum,transpose_smul,
    pfaffianCoordinateMatrices_skew]

end SelmerRank.HigherSiegel
