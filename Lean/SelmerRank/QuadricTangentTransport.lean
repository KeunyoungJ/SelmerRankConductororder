import SelmerRank.MatrixSpanTangentTransport
import SelmerRank.SLAdjointDeterminant
import SelmerRank.QuadricInvariantTangent

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {k : Type} [Field k]

def quadricTangentVector (a : Fin 20→k)
    (X : Matrix (Fin 2) (Fin 2) k) (Y : Matrix (Fin 4) (Fin 4) k) : Fin 20→k :=
  quadricTensorCoefficients (matrixSpanTangentMatrices (quadricMatrixTensor a) X Y)

theorem quadricTangentVector_tensor (a : Fin 20→k)
    (X : Matrix (Fin 2) (Fin 2) k) (Y : Matrix (Fin 4) (Fin 4) k) :
    quadricMatrixTensor (quadricTangentVector a X Y) =
      matrixSpanTangentMatrices (quadricMatrixTensor a) X Y := by
  apply quadricTensor_of_coefficients
  exact matrixSpanTangentMatrices_symmetric _ _ _ (quadricTensor_symmetric a)

theorem quadricTangentVector_transform (a : Fin 20→k)
    (g X X' : Matrix (Fin 2) (Fin 2) k) (h Y Y' : Matrix (Fin 4) (Fin 4) k)
    (hg : g*X=X'*g) (hh : h*Y=Y'*h) :
    quadricTangentVector (quadricActionMatrix g h *ᵥ a) X Y =
      quadricActionMatrix g h *ᵥ quadricTangentVector a X' Y' := by
  rw [quadricActionMatrix_field,quadricActionMatrix_field]
  unfold quadricTangentVector
  have he : quadricMatrixTensor (quadricVectorTransform a g h) =
      matrixSpanTransform (quadricMatrixTensor a) g h := quadricVectorTransform_tensor a g h
  rw [he]
  change quadricTensorCoefficients (matrixSpanTangentMatrices (matrixSpanTransform (quadricMatrixTensor a) g h) X Y) =
    quadricTensorCoefficients (matrixSpanTransform
      (quadricMatrixTensor (quadricTangentVector a X' Y')) g h)
  rw [quadricTangentVector_tensor]
  apply congrArg quadricTensorCoefficients
  funext i
  exact matrixSpanTangent_transport _ _ _ _ _ _ _ hg hh i

theorem quadricTangentMatrix_column (a : Fin 20→k) (j : SLChartIndex 1⊕SLChartIndex 3) :
    (fun i=>quadricTangentMatrix a i (quadricChartIndex j)) =
      quadricTangentVector a (chartSpanDirection j) (chartCongruenceDirection j) := by
  funext i
  exact quadricSLChart_derivative a i j

def quadricAdjointBlock (g g' : Matrix (Fin 2) (Fin 2) k)
    (h h' : Matrix (Fin 4) (Fin 4) k) :
    Matrix (SLChartIndex 1⊕SLChartIndex 3) (SLChartIndex 1⊕SLChartIndex 3) k :=
  fromBlocks (slAdjointMatrix (s:=1) (by decide) g g') 0 0
    (slAdjointMatrix (s:=3) (by decide) h h')

def quadricAdjointMatrix (g g' : Matrix (Fin 2) (Fin 2) k)
    (h h' : Matrix (Fin 4) (Fin 4) k) : Matrix (Fin 18) (Fin 18) k :=
  (quadricAdjointBlock g g' h h').submatrix quadricChartIndex.symm quadricChartIndex.symm

theorem quadricAdjointMatrix_det (g g' : Matrix (Fin 2) (Fin 2) k)
    (h h' : Matrix (Fin 4) (Fin 4) k)
    (hgg : g'*g=1) (hhh : h'*h=1) (hg : g.det=1) (hg' : g'.det=1)
    (hh : h.det=1) (hh' : h'.det=1) :
    (quadricAdjointMatrix g g' h h').det=1 := by
  unfold quadricAdjointMatrix quadricAdjointBlock
  rw [det_submatrix_equiv_self,det_fromBlocks_zero₂₁,
    slAdjointMatrix_det _ _ _ hgg hg hg',slAdjointMatrix_det _ _ _ hhh hh hh',one_mul]

theorem quadricAdjointBlock_span (g g' : Matrix (Fin 2) (Fin 2) k)
    (h h' : Matrix (Fin 4) (Fin 4) k) (hgg : g'*g=1)
    (j : SLChartIndex 1⊕SLChartIndex 3) :
    ∑ i,quadricAdjointBlock g g' h h' i j • chartSpanDirection (R:=k) i =
      g*chartSpanDirection j*g' := by
  rw [Fintype.sum_sum_type]
  cases j with
  | inl j =>
    simp only [quadricAdjointBlock,fromBlocks_apply₁₁,fromBlocks_apply₂₁,Matrix.zero_apply,
      chartSpanDirection,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,add_zero]
    exact slAdjointMatrix_expansion _ _ _ hgg _
  | inr j =>
    simp [quadricAdjointBlock,chartSpanDirection]

theorem quadricAdjointBlock_congruence (g g' : Matrix (Fin 2) (Fin 2) k)
    (h h' : Matrix (Fin 4) (Fin 4) k) (hhh : h'*h=1)
    (j : SLChartIndex 1⊕SLChartIndex 3) :
    ∑ i,quadricAdjointBlock g g' h h' i j • chartCongruenceDirection (R:=k) i =
      h*chartCongruenceDirection j*h' := by
  rw [Fintype.sum_sum_type]
  cases j with
  | inl j => simp [quadricAdjointBlock,chartCongruenceDirection]
  | inr j =>
    simp only [quadricAdjointBlock,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.zero_apply,
      chartCongruenceDirection,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,zero_add]
    exact slAdjointMatrix_expansion _ _ _ hhh _

/-- Actual 20-by-18 tangent matrix transport. Both change of basis
matrices are the actual matrices of the action on the representation
and conjugation on the chart's Lie directions. -/
theorem quadricTangentMatrix_transport (a : Fin 20→k)
    (g g' : Matrix (Fin 2) (Fin 2) k) (h h' : Matrix (Fin 4) (Fin 4) k)
    (hgg : g'*g=1) (hhh : h'*h=1) :
    quadricTangentMatrix (quadricActionMatrix g h *ᵥ a) =
      quadricActionMatrix g h * quadricTangentMatrix a * quadricAdjointMatrix g g' h h' := by
  let L := quadricActionMatrix g h
  let A := quadricTangentMatrix a
  let G := quadricAdjointMatrix g g' h h'
  have hs (j : SLChartIndex 1⊕SLChartIndex 3) :
      (fun i=>(A*G) i (quadricChartIndex j)) =
        quadricTangentVector a (g*chartSpanDirection j*g') (h*chartCongruenceDirection j*h') := by
    funext i
    change (∑ l,A i l*G l (quadricChartIndex j))=_
    rw [←Equiv.sum_comp quadricChartIndex]
    have he (l : SLChartIndex 1⊕SLChartIndex 3) :
        G (quadricChartIndex l) (quadricChartIndex j)=quadricAdjointBlock g g' h h' l j := by
      simp [G,quadricAdjointMatrix]
    simp_rw [he]
    change (∑ l,quadricTangentMatrix a i (quadricChartIndex l)*quadricAdjointBlock g g' h h' l j)=_
    simp_rw [show ∀ l,quadricTangentMatrix a i (quadricChartIndex l)=quadricTangentVector a
      (chartSpanDirection l) (chartCongruenceDirection l) i from fun l=>congrFun (quadricTangentMatrix_column a l) i]
    rw [←quadricAdjointBlock_span g g' h h' hgg j,←quadricAdjointBlock_congruence g g' h h' hhh j]
    change (∑ l,quadricTangentVector a (chartSpanDirection l) (chartCongruenceDirection l) i *
      quadricAdjointBlock g g' h h' l j)=
      matrixSpanTangent (quadricMatrixTensor a) _ _ _ _ _
    rw [matrixSpanTangent_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  apply Matrix.ext
  intro i l
  let j := quadricChartIndex.symm l
  have hj : quadricChartIndex j=l := quadricChartIndex.apply_symm_apply l
  rw [←hj,Matrix.mul_assoc]
  change quadricTangentMatrix (L *ᵥ a) i (quadricChartIndex j) =
    (L * (A*G)) i (quadricChartIndex j)
  rw [show quadricTangentMatrix (L *ᵥ a) i (quadricChartIndex j)=
      quadricTangentVector (L *ᵥ a) (chartSpanDirection j) (chartCongruenceDirection j) i from
      congrFun (quadricTangentMatrix_column _ j) i]
  have hX : g*chartSpanDirection (R:=k) j=(g*chartSpanDirection j*g')*g := by
    rw [Matrix.mul_assoc (g*chartSpanDirection j),hgg,Matrix.mul_one]
  have hY : h*chartCongruenceDirection (R:=k) j=(h*chartCongruenceDirection j*h')*h := by
    rw [Matrix.mul_assoc (h*chartCongruenceDirection j),hhh,Matrix.mul_one]
  rw [show quadricTangentVector (L *ᵥ a) (chartSpanDirection j) (chartCongruenceDirection j)=
      L *ᵥ quadricTangentVector a (g*chartSpanDirection j*g') (h*chartCongruenceDirection j*h') from
      quadricTangentVector_transform a g _ _ h _ _ hX hY,←hs]
  rfl

end SelmerRank
