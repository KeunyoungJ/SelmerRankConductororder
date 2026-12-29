import SelmerRank.HigherPfaffianSpanAction
import SelmerRank.HigherPfaffianDiagonal
import SelmerRank.HigherPfaffianCongruenceDet

/-! Relative discriminant identity for the actual fifteen-row
determinant. Diagonals and transvections generate each GL factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F] [CharZero F]

theorem relative_factor (G : Matrix (Fin 5) (Fin 5) F) (hg : G.det ≠ 0) (b : Bool)
    (x : Fin 50 → F) :
    pfaffianDiscriminant (pfaffianVectorTransform x (if b then G else 1) (if b then 1 else G)) =
      (if b then G.det else G.det^2)^12 * pfaffianDiscriminant x := by
  let P (A : Matrix (Fin 5) (Fin 5) F) := ∀ y : Fin 50 → F,
    pfaffianDiscriminant (pfaffianVectorTransform y (if b then A else 1) (if b then 1 else A)) =
      (if b then A.det else A.det^2)^12 * pfaffianDiscriminant y
  have h : P G := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P G hg
    · intro d _ y
      cases b
      · simpa [det_one] using diagonal_discriminant y (fun _ => 1) d
      · simpa [det_one] using diagonal_discriminant y d (fun _ => 1)
    · intro t y
      have hd : (transvection t.i t.j t.c).det = 1 := det_transvection_of_ne t.i t.j t.hij t.c
      cases b
      · simpa [hd,TransvectionStruct.toMatrix] using congruence_disc y t.i t.j t.hij t.c
      · simpa [hd,TransvectionStruct.toMatrix] using span_disc y t.i t.j t.hij t.c
    · intro A B _ _ hA hB y
      have he := hB (pfaffianVectorTransform y (if b then A else 1) (if b then 1 else A))
      rw [hA,pfaffianVectorTransform_mul] at he
      cases b <;> simp [det_mul,mul_pow] at he ⊢ <;> rw [he] <;> ring
  exact h x

theorem pfaffian_relative : FisherPfaffianRelativeInvariantInput := by
  intro F _ _ x g h hg hh
  have h₁ := relative_factor g hg true x
  have h₂ := relative_factor h hh false (pfaffianVectorTransform x g 1)
  change pfaffianDiscriminant (pfaffianVectorTransform x g 1) = g.det^12 * _ at h₁
  change pfaffianDiscriminant (pfaffianVectorTransform (pfaffianVectorTransform x g 1) 1 h) =
    (h.det^2)^12 * _ at h₂
  rw [pfaffianVectorTransform_mul,mul_one,one_mul,h₁] at h₂
  rw [h₂,mul_pow]
  ring

end SelmerRank.HigherSiegel
