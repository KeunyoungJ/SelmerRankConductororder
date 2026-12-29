import SelmerRank.HigherSLChartDerivative
import SelmerRank.RegularPolynomialImage

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {k : Type} [Field k]

theorem matrixSpanTangent_sum {ι : Type} [Fintype ι] {m n : ℕ}
    (A : Fin m→Matrix (Fin n) (Fin n) k) (c : ι→k)
    (X : ι→Matrix (Fin m) (Fin m) k) (Y : ι→Matrix (Fin n) (Fin n) k)
    (i : Fin m) (j l : Fin n) :
    matrixSpanTangent A (∑ t,c t • X t) (∑ t,c t • Y t) i j l =
      ∑ t,c t * matrixSpanTangent A (X t) (Y t) i j l := by
  have hX : (∑ a : Fin m, (∑ t,c t * X t a i)*A a j l) =
      ∑ t,c t * (∑ a,X t a i*A a j l) := by
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  have hY : (∑ a : Fin n, (∑ t,c t * Y t a j)*A i a l) =
      ∑ t,c t * (∑ a,Y t a j*A i a l) := by
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  have hZ : (∑ a : Fin n, A i j a*(∑ t,c t * Y t a l)) =
      ∑ t,c t * (∑ a,A i j a*Y t a l) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp only [matrixSpanTangent,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_add_distrib]
  rw [hX,hY,hZ]
  simp only [mul_add,Finset.sum_add_distrib]

theorem chart_direction_trace {m n : ℕ} (j : SLChartIndex m ⊕ SLChartIndex n) :
    (chartSpanDirection (R:=k) j).trace=0 ∧ (chartCongruenceDirection (R:=k) j).trace=0 := by
  cases j <;> simp [chartSpanDirection,chartCongruenceDirection,slChartTangent_trace_zero]

theorem chart_direction_independent {m n : ℕ} (c : SLChartIndex m ⊕ SLChartIndex n → k)
    (hX : ∑ j,c j • chartSpanDirection (R:=k) j = 0)
    (hY : ∑ j,c j • chartCongruenceDirection (R:=k) j = 0) : ∀ j,c j=0 := by
  rw [Fintype.sum_sum_type] at hX hY
  simp only [chartSpanDirection,chartCongruenceDirection,Sum.elim_inl,Sum.elim_inr,smul_zero,
    Finset.sum_const_zero,add_zero,zero_add] at hX hY
  intro j
  cases j with
  | inl j => exact Fintype.linearIndependent_iff.mp slChartTangent_independent _ hX j
  | inr j => exact Fintype.linearIndependent_iff.mp slChartTangent_independent _ hY j

def quadricSectionProjection : Fin 18→Fin 20 :=
  ![0,1,2,3,4,5,6,7,8,9,12,13,14,15,16,17,18,19]

def pfaffianSectionProjection : Fin 48→Fin 50 :=
  ![1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,
    26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]

theorem quadric_projection_cover (i : Fin 20) (hi : i≠11) (hj : i≠10) :
    ∃ j,quadricSectionProjection j=i := by
  fin_cases i <;> first | exact (hi rfl).elim | exact (hj rfl).elim | decide

theorem pfaffian_projection_cover (i : Fin 50) (hi : i≠10) (hj : i≠0) :
    ∃ j,pfaffianSectionProjection j=i := by
  fin_cases i <;> first | exact (hi rfl).elim | exact (hj rfl).elim | decide

theorem quadricSLChart_section_minor (A B : k) (hu : (24:k)≠0) :
    (Matrix.of fun i j : Fin 18=>eval (fun _=>0)
      (pderiv j (quadricSLChart (SectionKernel.quadricSection A B) (quadricSectionProjection i)))).det≠0 := by
  intro hdet
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let c := fun j : SLChartIndex 1 ⊕ SLChartIndex 3=>v (quadricChartIndex j)
  let X := ∑ j,c j • chartSpanDirection (R:=k) j
  let Y := ∑ j,c j • chartCongruenceDirection (R:=k) j
  have hx : X.trace=0 := by simp [X,Matrix.trace_sum,Matrix.trace_smul,chart_direction_trace]
  have hy : Y.trace=0 := by simp [Y,Matrix.trace_sum,Matrix.trace_smul,chart_direction_trace]
  have hker : ∀ i : Fin 20, i≠11 → i≠10 → let t := quadricTorusIndex i
      SectionKernel.tangent (SectionKernel.quadricSectionMatrices A B) X Y t.1 t.2.1 t.2.2=0 := by
    intro i hi hj
    obtain ⟨z,rfl⟩ := quadric_projection_cover i hi hj
    have hh : ∑ j : Fin 18, eval (fun _=>0)
        (pderiv j (quadricSLChart (SectionKernel.quadricSection A B) (quadricSectionProjection z)))*v j=0 :=
      congrFun he z
    rw [←Equiv.sum_comp quadricChartIndex] at hh
    simp_rw [quadricSLChart_derivative] at hh
    change matrixSpanTangent (quadricMatrixTensor (SectionKernel.quadricSection A B)) X Y _ _ _=0
    rw [matrixSpanTangent_sum]
    refine Eq.trans (Finset.sum_congr rfl (fun j _=>mul_comm _ _)) hh
  obtain ⟨hX,hY⟩ := SectionKernel.quadric_kernel A B hu X Y hx hy hker
  have h := chart_direction_independent c hX hY
  apply hv
  funext j
  have he := h (quadricChartIndex.symm j)
  change v (quadricChartIndex (quadricChartIndex.symm j))=0 at he
  rw [Equiv.apply_symm_apply] at he
  exact he

theorem pfaffianSLChart_section_minor (A B : k) (hu : (30:k)≠0) :
    (Matrix.of fun i j : Fin 48=>eval (fun _=>0)
      (pderiv j (pfaffianSLChart (SectionKernel.pfaffianSection A B) (pfaffianSectionProjection i)))).det≠0 := by
  intro hdet
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let c := fun j : SLChartIndex 4 ⊕ SLChartIndex 4=>v (pfaffianChartIndex j)
  let X := ∑ j,c j • chartSpanDirection (R:=k) j
  let Y := ∑ j,c j • chartCongruenceDirection (R:=k) j
  have hx : X.trace=0 := by simp [X,Matrix.trace_sum,Matrix.trace_smul,chart_direction_trace]
  have hy : Y.trace=0 := by simp [Y,Matrix.trace_sum,Matrix.trace_smul,chart_direction_trace]
  have hker : ∀ i : Fin 50, i≠10 → i≠0 → let t := pfaffianTorusIndex i
      SectionKernel.tangent (pfaffianCoordinateMatrices (SectionKernel.pfaffianSection A B)) X Y t.1 t.2.1 t.2.2=0 := by
    intro i hi hj
    obtain ⟨z,rfl⟩ := pfaffian_projection_cover i hi hj
    have hh : ∑ j : Fin 48, eval (fun _=>0)
        (pderiv j (pfaffianSLChart (SectionKernel.pfaffianSection A B) (pfaffianSectionProjection z)))*v j=0 :=
      congrFun he z
    rw [←Equiv.sum_comp pfaffianChartIndex] at hh
    simp_rw [pfaffianSLChart_derivative] at hh
    change matrixSpanTangent (pfaffianCoordinateMatrices (SectionKernel.pfaffianSection A B)) X Y _ _ _=0
    rw [matrixSpanTangent_sum]
    refine Eq.trans (Finset.sum_congr rfl (fun j _=>mul_comm _ _)) hh
  obtain ⟨hX,hY⟩ := SectionKernel.pfaffian_kernel A B hu X Y hx hy hker
  have h := chart_direction_independent c hX hY
  apply hv
  funext j
  have he := h (pfaffianChartIndex.symm j)
  change v (pfaffianChartIndex (pfaffianChartIndex.symm j))=0 at he
  rw [Equiv.apply_symm_apply] at he
  exact he

end SelmerRank
