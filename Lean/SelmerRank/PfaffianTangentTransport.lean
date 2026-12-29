import SelmerRank.MatrixSpanTangentTransport
import SelmerRank.SLAdjointDeterminant
import SelmerRank.PfaffianInvariantTangent

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {k : Type} [Field k]

def pfaffianTangentVector (a : Fin 50→k)
    (X : Matrix (Fin 5) (Fin 5) k) (Y : Matrix (Fin 5) (Fin 5) k) : Fin 50→k :=
  pfaffianTensorCoefficients (matrixSpanTangentMatrices (pfaffianCoordinateMatrices a) X Y)

theorem pfaffianTangentVector_tensor (h₂ : (2:k)≠0) (a : Fin 50→k)
    (X : Matrix (Fin 5) (Fin 5) k) (Y : Matrix (Fin 5) (Fin 5) k) :
    pfaffianCoordinateMatrices (pfaffianTangentVector a X Y) =
      matrixSpanTangentMatrices (pfaffianCoordinateMatrices a) X Y := by
  apply pfaffianTensor_of_coefficients_two_ne_zero h₂
  intro i
  rw [matrixSpanTangentMatrices_eq]
  simp only [transpose_add,transpose_sum,transpose_smul,pfaffianCoordinateMatrices_skew,
    transpose_mul,transpose_transpose,smul_neg,Finset.sum_neg_distrib,Matrix.neg_mul,Matrix.mul_neg]
  abel

theorem pfaffianTangentVector_transform (h₂ : (2:k)≠0) (a : Fin 50→k)
    (g X X' : Matrix (Fin 5) (Fin 5) k) (h Y Y' : Matrix (Fin 5) (Fin 5) k)
    (hg : g*X=X'*g) (hh : h*Y=Y'*h) :
    pfaffianTangentVector (pfaffianActionMatrix g h *ᵥ a) X Y =
      pfaffianActionMatrix g h *ᵥ pfaffianTangentVector a X' Y' := by
  rw [pfaffianActionMatrix_field,pfaffianActionMatrix_field]
  unfold pfaffianTangentVector
  have he : pfaffianCoordinateMatrices (pfaffianVectorTransform a g h) =
      matrixSpanTransform (pfaffianCoordinateMatrices a) g h := pfaffianVectorTransform_tensor_two_ne_zero h₂ a g h
  rw [he]
  change pfaffianTensorCoefficients (matrixSpanTangentMatrices (matrixSpanTransform (pfaffianCoordinateMatrices a) g h) X Y) =
    pfaffianTensorCoefficients (matrixSpanTransform
      (pfaffianCoordinateMatrices (pfaffianTangentVector a X' Y')) g h)
  rw [pfaffianTangentVector_tensor h₂]
  apply congrArg pfaffianTensorCoefficients
  funext i
  exact matrixSpanTangent_transport _ _ _ _ _ _ _ hg hh i

theorem pfaffianTangentMatrix_column (a : Fin 50→k) (j : SLChartIndex 4⊕SLChartIndex 4) :
    (fun i=>pfaffianTangentMatrix a i (pfaffianChartIndex j)) =
      pfaffianTangentVector a (chartSpanDirection j) (chartCongruenceDirection j) := by
  funext i
  exact pfaffianSLChart_derivative a i j

def pfaffianAdjointBlock (g g' : Matrix (Fin 5) (Fin 5) k)
    (h h' : Matrix (Fin 5) (Fin 5) k) :
    Matrix (SLChartIndex 4⊕SLChartIndex 4) (SLChartIndex 4⊕SLChartIndex 4) k :=
  fromBlocks (slAdjointMatrix (s:=4) (by decide) g g') 0 0
    (slAdjointMatrix (s:=4) (by decide) h h')

def pfaffianAdjointMatrix (g g' : Matrix (Fin 5) (Fin 5) k)
    (h h' : Matrix (Fin 5) (Fin 5) k) : Matrix (Fin 48) (Fin 48) k :=
  (pfaffianAdjointBlock g g' h h').submatrix pfaffianChartIndex.symm pfaffianChartIndex.symm

theorem pfaffianAdjointMatrix_det (g g' : Matrix (Fin 5) (Fin 5) k)
    (h h' : Matrix (Fin 5) (Fin 5) k)
    (hgg : g'*g=1) (hhh : h'*h=1) (hg : g.det=1) (hg' : g'.det=1)
    (hh : h.det=1) (hh' : h'.det=1) :
    (pfaffianAdjointMatrix g g' h h').det=1 := by
  unfold pfaffianAdjointMatrix pfaffianAdjointBlock
  rw [det_submatrix_equiv_self,det_fromBlocks_zero₂₁,
    slAdjointMatrix_det _ _ _ hgg hg hg',slAdjointMatrix_det _ _ _ hhh hh hh',one_mul]

theorem pfaffianAdjointBlock_span (g g' : Matrix (Fin 5) (Fin 5) k)
    (h h' : Matrix (Fin 5) (Fin 5) k) (hgg : g'*g=1)
    (j : SLChartIndex 4⊕SLChartIndex 4) :
    ∑ i,pfaffianAdjointBlock g g' h h' i j • chartSpanDirection (R:=k) i =
      g*chartSpanDirection j*g' := by
  rw [Fintype.sum_sum_type]
  cases j with
  | inl j =>
    simp only [pfaffianAdjointBlock,fromBlocks_apply₁₁,fromBlocks_apply₂₁,Matrix.zero_apply,
      chartSpanDirection,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,add_zero]
    exact slAdjointMatrix_expansion _ _ _ hgg _
  | inr j =>
    simp [pfaffianAdjointBlock,chartSpanDirection]

theorem pfaffianAdjointBlock_congruence (g g' : Matrix (Fin 5) (Fin 5) k)
    (h h' : Matrix (Fin 5) (Fin 5) k) (hhh : h'*h=1)
    (j : SLChartIndex 4⊕SLChartIndex 4) :
    ∑ i,pfaffianAdjointBlock g g' h h' i j • chartCongruenceDirection (R:=k) i =
      h*chartCongruenceDirection j*h' := by
  rw [Fintype.sum_sum_type]
  cases j with
  | inl j => simp [pfaffianAdjointBlock,chartCongruenceDirection]
  | inr j =>
    simp only [pfaffianAdjointBlock,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.zero_apply,
      chartCongruenceDirection,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,zero_add]
    exact slAdjointMatrix_expansion _ _ _ hhh _

/-- Actual 50-by-48 tangent matrix transport. Both change of basis
matrices are the actual matrices of the action on the representation
and conjugation on the chart's Lie directions. -/
theorem pfaffianTangentMatrix_transport (h₂ : (2:k)≠0) (a : Fin 50→k)
    (g g' : Matrix (Fin 5) (Fin 5) k) (h h' : Matrix (Fin 5) (Fin 5) k)
    (hgg : g'*g=1) (hhh : h'*h=1) :
    pfaffianTangentMatrix (pfaffianActionMatrix g h *ᵥ a) =
      pfaffianActionMatrix g h * pfaffianTangentMatrix a * pfaffianAdjointMatrix g g' h h' := by
  let L := pfaffianActionMatrix g h
  let A := pfaffianTangentMatrix a
  let G := pfaffianAdjointMatrix g g' h h'
  have hs (j : SLChartIndex 4⊕SLChartIndex 4) :
      (fun i=>(A*G) i (pfaffianChartIndex j)) =
        pfaffianTangentVector a (g*chartSpanDirection j*g') (h*chartCongruenceDirection j*h') := by
    funext i
    change (∑ l,A i l*G l (pfaffianChartIndex j))=_
    rw [←Equiv.sum_comp pfaffianChartIndex]
    have he (l : SLChartIndex 4⊕SLChartIndex 4) :
        G (pfaffianChartIndex l) (pfaffianChartIndex j)=pfaffianAdjointBlock g g' h h' l j := by
      simp [G,pfaffianAdjointMatrix]
    simp_rw [he]
    change (∑ l,pfaffianTangentMatrix a i (pfaffianChartIndex l)*pfaffianAdjointBlock g g' h h' l j)=_
    simp_rw [show ∀ l,pfaffianTangentMatrix a i (pfaffianChartIndex l)=pfaffianTangentVector a
      (chartSpanDirection l) (chartCongruenceDirection l) i from fun l=>congrFun (pfaffianTangentMatrix_column a l) i]
    rw [←pfaffianAdjointBlock_span g g' h h' hgg j,←pfaffianAdjointBlock_congruence g g' h h' hhh j]
    change (∑ l,pfaffianTangentVector a (chartSpanDirection l) (chartCongruenceDirection l) i *
      pfaffianAdjointBlock g g' h h' l j)=
      matrixSpanTangent (pfaffianCoordinateMatrices a) _ _ _ _ _
    rw [matrixSpanTangent_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  apply Matrix.ext
  intro i l
  let j := pfaffianChartIndex.symm l
  have hj : pfaffianChartIndex j=l := pfaffianChartIndex.apply_symm_apply l
  rw [←hj,Matrix.mul_assoc]
  change pfaffianTangentMatrix (L *ᵥ a) i (pfaffianChartIndex j) =
    (L * (A*G)) i (pfaffianChartIndex j)
  rw [show pfaffianTangentMatrix (L *ᵥ a) i (pfaffianChartIndex j)=
      pfaffianTangentVector (L *ᵥ a) (chartSpanDirection j) (chartCongruenceDirection j) i from
      congrFun (pfaffianTangentMatrix_column _ j) i]
  have hX : g*chartSpanDirection (R:=k) j=(g*chartSpanDirection j*g')*g := by
    rw [Matrix.mul_assoc (g*chartSpanDirection j),hgg,Matrix.mul_one]
  have hY : h*chartCongruenceDirection (R:=k) j=(h*chartCongruenceDirection j*h')*h := by
    rw [Matrix.mul_assoc (h*chartCongruenceDirection j),hhh,Matrix.mul_one]
  rw [show pfaffianTangentVector (L *ᵥ a) (chartSpanDirection j) (chartCongruenceDirection j)=
      L *ᵥ pfaffianTangentVector a (g*chartSpanDirection j*g') (h*chartCongruenceDirection j*h') from
      pfaffianTangentVector_transform h₂ a g _ _ h _ _ hX hY,←hs]
  rfl

end SelmerRank
