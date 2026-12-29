import SelmerRank.HigherPfaffianQuadraticRows

/-! Diagonal changes of basis in the five linear variables and in
the congruence factor. The signed and differential rows transform
with different characters. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F] [CharZero F]

theorem diagonal_entry (x : Fin 50 → F) (g h : Fin 5 → F) (a i j : Fin 5) :
    pfaffianCoordinateMatrices (pfaffianVectorTransform x (diagonal g) (diagonal h)) a i j =
      g a * h i * h j * pfaffianCoordinateMatrices x a i j := by
  rw [pfaffianVectorTransform_tensor]
  exact matrixSpanTransform_diagonal _ _ _ _ _ _

theorem diagonal_signed (x : Fin 50 → F) (g h : Fin 5 → F) (i r s : Fin 5) :
    pfaffianOrderedCoefficient (pfaffianVectorTransform x (diagonal g) (diagonal h)) i r s =
      (∏ j : Fin 4, h (i.succAbove j)) * (g r * g s) * pfaffianOrderedCoefficient x i r s := by
  unfold pfaffianOrderedCoefficient
  simp only [diagonal_entry,Fin.prod_univ_succ]
  rw [show (Fin.succ (0:Fin 3)) = 1 from rfl, show (Fin.succ (Fin.succ (0:Fin 2))) = 2 from rfl,
    show (Fin.succ (Fin.succ (Fin.succ (0:Fin 1)))) = 3 from rfl]
  ring

theorem diagonal_polar (x : Fin 50 → F) (g h : Fin 5 → F) (i r s : Fin 5) :
    pfaffianDerivativeCoefficient (pfaffianVectorTransform x (diagonal g) (diagonal h)) i r s =
      (∏ j : Fin 4, h (i.succAbove j)) * (g r * g s) * pfaffianDerivativeCoefficient x i r s := by
  rw [pfaffianDerivativeCoefficient,diagonal_signed,diagonal_signed,pfaffianDerivativeCoefficient,mul_comm (g s)]
  ring

omit [CharZero F] in
theorem diagonal_complement (h : Fin 5 → F) (i : Fin 5) :
    (∏ j : Fin 4, h (i.succAbove j)) * h i = ∏ j, h j := by
  simp only [Fin.prod_univ_succ]
  fin_cases i <;> norm_num [Fin.succAbove] <;> ring

theorem diagonal_omega (x : Fin 50 → F) (g h : Fin 5 → F) (k : Fin 10) (r s : Fin 5) :
    let b := pfaffianOmegaComplement k
    pfaffianOmegaOrderedCoefficient (pfaffianVectorTransform x (diagonal g) (diagonal h)) k r s =
      ((∏ j, h j)^2 * (g b.1 * g b.2.1 * g b.2.2.1)) * (g r * g s) *
      pfaffianOmegaOrderedCoefficient x k r s := by
  intro b
  unfold pfaffianOmegaOrderedCoefficient
  simp only [diagonal_entry,diagonal_polar,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_two]
  nth_rw 1 [←diagonal_complement h i]
  rw [←diagonal_complement h j]
  dsimp only [b]
  ring


def diagonalRowFactor (g h : Fin 5 → F) (i : Fin 15) : F :=
  if hi : i.val < 5 then ∏ j : Fin 4, h (Fin.succAbove ⟨i.val,hi⟩ j)
  else
    let b := pfaffianOmegaComplement ⟨i.val-5, by omega⟩
    (∏ j, h j)^2 * (g b.1 * g b.2.1 * g b.2.2.1)

def diagonalColumnFactor (g : Fin 5 → F) (j : Fin 15) : F :=
  g (pfaffianQuadraticMonomial j).1 * g (pfaffianQuadraticMonomial j).2

theorem diagonal_disc_matrix (x : Fin 50 → F) (g h : Fin 5 → F) :
    pfaffianDiscriminantMatrix (pfaffianVectorTransform x (diagonal g) (diagonal h)) =
      diagonal (diagonalRowFactor g h) * pfaffianDiscriminantMatrix x *
        diagonal (diagonalColumnFactor g) := by
  ext i j
  rw [mul_diagonal,diagonal_mul]
  simp only [pfaffianDiscriminantMatrix,diagonalRowFactor,diagonalColumnFactor,orderedQuadraticCoeff]
  split_ifs
  all_goals simp only [diagonal_signed,diagonal_omega]
  all_goals ring

theorem diagonal_discriminant (x : Fin 50 → F) (g h : Fin 5 → F) :
    pfaffianDiscriminant (pfaffianVectorTransform x (diagonal g) (diagonal h)) =
      ((diagonal g).det * (diagonal h).det^2)^12 * pfaffianDiscriminant x := by
  unfold pfaffianDiscriminant
  rw [diagonal_disc_matrix,det_mul,det_mul,det_diagonal,det_diagonal,det_diagonal,det_diagonal]
  simp [diagonalColumnFactor,diagonalRowFactor,Fin.prod_univ_succ,pfaffianOmegaComplement,
    pfaffianQuadraticMonomial,Fin.succAbove]
  ring

end SelmerRank.HigherSiegel
