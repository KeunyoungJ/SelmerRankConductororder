import SelmerRank.SLChartIndependence
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix Module
open scoped Classical BigOperators Kronecker

namespace SelmerRank
variable {k : Type} [Field k] {s : ℕ}
local notation "M" => Matrix (Fin (s+1)) (Fin (s+1)) k
local notation "I" => SLChartIndex s

def slFullBasisVector : I ⊕ Unit→M :=
  Sum.elim slChartTangent (fun _=>Matrix.single 0 0 1)

theorem slFullBasisVector_trace (i : I ⊕ Unit) :
    (slFullBasisVector (k:=k) i).trace=Sum.elim (fun _=>0) (fun _=>1) i := by
  cases i <;> simp [slFullBasisVector,slChartTangent_trace_zero,trace_single_eq_same]

theorem slFullBasisVector_independent : LinearIndependent k (slFullBasisVector (k:=k) (s:=s)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have htr := congrArg Matrix.trace hc
  rw [Matrix.trace_sum] at htr
  simp only [Matrix.trace_smul,smul_eq_mul,Matrix.trace_zero,slFullBasisVector_trace,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,mul_zero,mul_one,Finset.sum_const_zero,zero_add,Fintype.sum_unique] at htr
  rw [Fintype.sum_sum_type] at hc
  have hz : (∑ j : Unit,c (Sum.inr j) • slFullBasisVector (k:=k) (s:=s) (Sum.inr j))=(0:M) := by
    rw [Fintype.sum_unique,htr,zero_smul]
  rw [hz,add_zero] at hc
  change ∑ i : I,c (Sum.inl i) • slChartTangent i=0 at hc
  cases i with
  | inl i => exact Fintype.linearIndependent_iff.mp slChartTangent_independent _ hc i
  | inr i => simpa using htr

def slFullBasis (hcard : Fintype.card (I ⊕ Unit)=(s+1)*(s+1)) :
    Basis (I ⊕ Unit) k M :=
  basisOfLinearIndependentOfCardEqFinrank' slFullBasisVector slFullBasisVector_independent
    (by rw [Module.finrank_matrix]; simpa using hcard)

theorem slFullBasis_apply (hcard : Fintype.card (I ⊕ Unit)=(s+1)*(s+1)) (i : I ⊕ Unit) :
    slFullBasis (k:=k) hcard i=slFullBasisVector i := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i

theorem slFullBasis_trace_repr (hcard : Fintype.card (I ⊕ Unit)=(s+1)*(s+1)) (A : M) :
    (slFullBasis hcard).repr A (Sum.inr ())=A.trace := by
  let b := slFullBasis (k:=k) hcard
  have he := congrArg Matrix.trace (b.sum_repr A)
  rw [Matrix.trace_sum] at he
  simp only [Matrix.trace_smul,smul_eq_mul,Fintype.sum_sum_type] at he
  simp_rw [show ∀ i,b i=slFullBasisVector i from slFullBasis_apply hcard,slFullBasisVector_trace] at he
  simpa only [Sum.elim_inl,Sum.elim_inr,mul_zero,mul_one,Finset.sum_const_zero,zero_add,Fintype.sum_unique] using he

def matrixSandwich {n : Type} [Fintype n] (g h : Matrix n n k) :
    Matrix n n k →ₗ[k] Matrix n n k where
  toFun A := g*A*h
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A := by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem matrixStdBasis_repr {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n k) (i j : n) :
    (Matrix.stdBasis k n n).repr A (i,j)=A i j := by
  let b := Matrix.stdBasis k n n
  have h := congrArg (fun A' : Matrix n n k=>A' i j) (b.sum_repr A)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
  rw [Finset.sum_eq_single (i,j)] at h
  · simpa [b,Matrix.stdBasis_eq_single,Matrix.single_apply] using h
  · intro p _ hp
    have he : ¬(p.1=i ∧ p.2=j) := fun h=>hp (Prod.ext h.1 h.2)
    rw [show b p=Matrix.single p.1 p.2 (1:k) from Matrix.stdBasis_eq_single _ _ _]
    simp [he]
  · simp

theorem matrixSandwich_det {n : Type} [Fintype n] [DecidableEq n]
    (g h : Matrix n n k) (hg : g.det=1) (hh : h.det=1) :
    (matrixSandwich g h).det=1 := by
  rw [←LinearMap.det_toMatrix (Matrix.stdBasis k n n)]
  have he : LinearMap.toMatrix (Matrix.stdBasis k n n) (Matrix.stdBasis k n n) (matrixSandwich g h)
      =g⊗ₖh.transpose := by
    ext ⟨i,j⟩ ⟨l,m⟩
    rw [LinearMap.toMatrix_apply,matrixStdBasis_repr,Matrix.stdBasis_eq_single]
    change (g*Matrix.single l m (1:k)*h : Matrix n n k) i j=g i l*h m j
    rw [Matrix.mul_apply,Finset.sum_eq_single m]
    · rw [Matrix.mul_single_apply_same,mul_one]
    · intro x _ hx
      rw [Matrix.mul_single_apply_of_ne (c:=1) l m i x hx g,zero_mul]
    · simp
  simp [he,det_kronecker,det_transpose,hg,hh]

def slAdjointMatrix (hcard : Fintype.card (I ⊕ Unit)=(s+1)*(s+1))
    (g h : M) : Matrix I I k :=
  fun i j=>(slFullBasis hcard).repr (g*slChartTangent j*h) (Sum.inl i)

theorem slAdjointMatrix_expansion (hcard : Fintype.card (I ⊕ Unit)=(s+1)*(s+1))
    (g h : M) (hgh : h*g=1) (j : I) :
    ∑ i,slAdjointMatrix hcard g h i j • slChartTangent i=g*slChartTangent j*h := by
  let b := slFullBasis (k:=k) hcard
  have he := b.sum_repr (g*slChartTangent j*h)
  have ht : (g*slChartTangent j*h).trace=0 := by
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hgh,Matrix.one_mul,slChartTangent_trace_zero]
  rw [Fintype.sum_sum_type] at he
  have hz : (∑ i : Unit,b.repr (g*slChartTangent j*h) (Sum.inr i) • b (Sum.inr i))=0 := by
    rw [Fintype.sum_unique]
    change (b.repr (g*slChartTangent j*h) (Sum.inr ()) : k) • b (Sum.inr ())=0
    rw [slFullBasis_trace_repr hcard,ht,zero_smul]
  rw [hz,add_zero] at he
  simp_rw [show ∀ i,b (Sum.inl i)=slChartTangent i from fun i=>slFullBasis_apply hcard _] at he
  exact he

/-- Conjugation on the actual trace-zero chart basis has determinant
one, proved by adjoining a trace-one matrix and using the Kronecker
determinant on the full matrix space. -/
theorem slAdjointMatrix_det (hcard : Fintype.card (I ⊕ Unit)=(s+1)*(s+1))
    (g h : M) (hgh : h*g=1) (hg : g.det=1) (hh : h.det=1) :
    (slAdjointMatrix hcard g h).det=1 := by
  let b := slFullBasis (k:=k) hcard
  let A := LinearMap.toMatrix b b (matrixSandwich g h)
  have hA : A.det=1 := by
    change (LinearMap.toMatrix b b (matrixSandwich g h)).det=1
    rw [LinearMap.det_toMatrix b]
    exact matrixSandwich_det g h hg hh
  have hentry (i j : I⊕Unit) : A i j=b.repr (g*b j*h) i := by
    simp only [A,LinearMap.toMatrix_apply,matrixSandwich,LinearMap.coe_mk,AddHom.coe_mk]
  have hblocks : A=fromBlocks (slAdjointMatrix hcard g h) A.toBlocks₁₂ 0 1 := by
    ext i j
    cases i <;> cases j
    · rename_i i j
      rw [hentry,fromBlocks_apply₁₁]
      rw [show b (Sum.inl j)=slChartTangent j from slFullBasis_apply _ _]
      rfl
    · rfl
    · rename_i i j
      cases i
      rw [hentry,fromBlocks_apply₂₁,Matrix.zero_apply]
      rw [slFullBasis_trace_repr,show b (Sum.inl j)=slChartTangent j from slFullBasis_apply _ _,
        Matrix.trace_mul_comm,←Matrix.mul_assoc,hgh,Matrix.one_mul,slChartTangent_trace_zero]
    · rename_i i j
      cases i
      cases j
      rw [hentry,fromBlocks_apply₂₂,Matrix.one_apply_eq]
      rw [slFullBasis_trace_repr,show b (Sum.inr ())=Matrix.single 0 0 1 from slFullBasis_apply _ _,
        Matrix.trace_mul_comm,←Matrix.mul_assoc,hgh,Matrix.one_mul,trace_single_eq_same]
  rw [hblocks,det_fromBlocks_zero₂₁,det_one,mul_one] at hA
  exact hA

end SelmerRank
