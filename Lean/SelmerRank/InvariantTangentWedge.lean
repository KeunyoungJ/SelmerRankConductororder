import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Complementary invariant minors from one augmented tangent
matrix. This identity avoids expanding the maximal tangent minors. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {k ι J : Type} [Field k] [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]

/-- With a complement U giving a nonsingular augmented tangent matrix,
every augmented determinant is proportional to the invariant Jacobian
on the corresponding two directions. The proof works with any number
of complementary coordinates. -/
theorem augmentedTangent_det (T : Matrix (ι⊕J) ι k)
    (D : Matrix J (ι⊕J) k) (U V : Matrix (ι⊕J) J k)
    (hDT : D*T=0) (hA : (fromCols T U).det≠0) :
    (fromCols T V).det*(D*U).det=(fromCols T U).det*(D*V).det := by
  let A := fromCols T U
  let W := A⁻¹*V
  let E : Matrix (ι⊕J) ι k := fromRows 1 0
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAE : A*E=T := by
    change fromCols T U * fromRows 1 0=T
    rw [fromCols_mul_fromRows,Matrix.mul_one,Matrix.mul_zero,add_zero]
  have hAW : A*W=V := Matrix.mul_nonsing_inv_cancel_left _ _ hu
  have hT : A⁻¹*T=E := by rw [←hAE,Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  have hB : A⁻¹*fromCols T V=fromBlocks 1 W.toRows₁ 0 W.toRows₂ := by
    rw [mul_fromCols,hT]
    change fromCols (fromRows 1 0) W=_
    nth_rw 1 [←fromRows_toRows W]
    exact fromCols_fromRows_eq_fromBlocks _ _ _ _
  have hdet : (fromCols T V).det=A.det*W.toRows₂.det := by
    calc
      _ = (A*(A⁻¹*fromCols T V)).det := by rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu]
      _ = _ := by rw [hB,det_mul,det_fromBlocks_zero₂₁,det_one,one_mul]
  have hD : D*V=(D*U)*W.toRows₂ := by
    rw [←hAW,←Matrix.mul_assoc]
    change (D*fromCols T U)*W=_
    rw [mul_fromCols,hDT]
    nth_rw 1 [←fromRows_toRows W]
    rw [fromCols_mul_fromRows,Matrix.zero_mul,zero_add]
  rw [hdet,hD,det_mul]
  dsimp [A]
  ring

/-- Transport the determinant relation under a change of target and
tangent coordinates preserving their determinant characters. -/
theorem augmentedTangent_transport (T : Matrix (ι⊕J) ι k)
    (D : Matrix J (ι⊕J) k) (U V : Matrix (ι⊕J) J k)
    (L : Matrix (ι⊕J) (ι⊕J) k) (G : Matrix ι ι k)
    (E : Matrix J (ι⊕J) k)
    (hDT : D*T=0) (hA : (fromCols T U).det≠0)
    (hL : L.det=1) (hG : G.det=1) (hE : E*L=D) :
    (fromCols (L*T*G) (L*V)).det*(D*U).det=(fromCols T U).det*(E*(L*V)).det := by
  have h : fromCols (L*T*G) (L*V)=L*(fromCols T V)*(fromBlocks G 0 0 1) := by
    rw [Matrix.mul_assoc L (fromCols T V),fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero,Matrix.mul_one,add_zero,zero_add,mul_fromCols,Matrix.mul_assoc]
  rw [h,det_mul,det_mul,det_fromBlocks_zero₂₁,det_one,hL,hG]
  simp only [mul_one,one_mul,←Matrix.mul_assoc,hE]
  exact augmentedTangent_det T D U V hDT hA

end SelmerRank
