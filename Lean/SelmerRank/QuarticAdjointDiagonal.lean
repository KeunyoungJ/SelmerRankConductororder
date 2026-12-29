import SelmerRank.QuarticAdjointTopology
import SelmerRank.QuarticNormalizedCoefficientIdeals

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField IsDedekindDomain
open scoped Classical MatrixGroups NumberField BigOperators nonZeroDivisors

namespace SelmerRank
variable {F : Type} [Field F]

theorem quarticUpperGL_diagonal_inv (t : Fˣ) :
    (quarticUpperGL t 0)⁻¹=quarticUpperGL t⁻¹ 0 := by
  apply inv_eq_of_mul_eq_one_right
  rw [quarticUpperGL_mul,mul_inv_cancel,mul_zero,add_zero,quarticUpperGL_one]

def quarticAdjointWeight (t : Fˣ) (i j : Fin 2) : Fˣ :=
  if i=j then 1 else if i=0 then t else t⁻¹

theorem quarticAdjoint_diagonal (t : Fˣ) (X : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    projectiveAdjoint (quarticUpperPGL t 0).unop X i j=(quarticAdjointWeight t i j:F)*X i j := by
  change projectiveAdjoint (ProjGenLinGroup.mk (quarticUpperGL t 0)) X i j=_
  rw [projectiveAdjoint_mk,glAdjoint,quarticUpperGL_diagonal_inv]
  fin_cases i <;> fin_cases j <;>
    simp [quarticUpperGL,quarticAdjointWeight,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  all_goals first | exact mul_comm _ _ | field_simp [t.ne_zero]

theorem quarticUpperDiagonal_inv (t : Fˣ) :
    (quarticUpperPGL t 0)⁻¹=quarticUpperPGL t⁻¹ 0 := by
  unfold quarticUpperPGL
  rw [←op_inv,←map_inv,quarticUpperGL_diagonal_inv]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quarticAdjoint_diagonal_bound (t : (LocalField v)ˣ) (n a : ℤ) (hn : 0≤n)
    (ht : localValuation v (t:LocalField v)=WithZero.exp (-n))
    (X : Matrix (Fin 2) (Fin 2) (LocalField v)) (hX : ∀ i j,localValuation v (X i j)≤WithZero.exp a) :
    ∀ i j,localValuation v (projectiveAdjoint (quarticUpperPGL t 0).unop X i j)≤WithZero.exp (a+n) := by
  have hw (i j : Fin 2) : localValuation v (quarticAdjointWeight t i j:LocalField v)≤WithZero.exp n := by
    fin_cases i <;> fin_cases j <;>
      simp [quarticAdjointWeight,ht,←WithZero.exp_zero,WithZero.exp_le_exp,hn]
  intro i j
  rw [quarticAdjoint_diagonal,map_mul]
  exact (mul_le_mul (hw i j) (hX i j) zero_le zero_le).trans_eq (by rw [←WithZero.exp_add,add_comm])

theorem quarticAdjoint_diagonal_inv_bound (t : (LocalField v)ˣ) (n a : ℤ) (hn : 0≤n)
    (ht : localValuation v (t:LocalField v)=WithZero.exp (-n))
    (X : Matrix (Fin 2) (Fin 2) (LocalField v)) (hX : ∀ i j,localValuation v (X i j)≤WithZero.exp a) :
    ∀ i j,localValuation v (projectiveAdjoint (quarticUpperPGL t 0).unop⁻¹ X i j)≤WithZero.exp (a+n) := by
  have he : (quarticUpperPGL t 0).unop⁻¹=(quarticUpperPGL t⁻¹ 0).unop := by
    rw [←unop_inv,quarticUpperDiagonal_inv]
  have hw (i j : Fin 2) : localValuation v (quarticAdjointWeight t⁻¹ i j:LocalField v)≤WithZero.exp n := by
    fin_cases i <;> fin_cases j <;>
      simp [quarticAdjointWeight,ht,←WithZero.exp_zero,WithZero.exp_le_exp,hn]
  intro i j
  rw [he,quarticAdjoint_diagonal,map_mul]
  exact (mul_le_mul (hw i j) (hX i j) zero_le zero_le).trans_eq (by rw [←WithZero.exp_add,add_comm])

theorem localQuarticU_adjoint_bound (g : LocalQuarticPGL v) (hg : g∈localQuarticU v)
    (t : (LocalField v)ˣ) (n : ℤ) (ht : localValuation v (t:LocalField v)=WithZero.exp (-n))
    (X : Matrix (Fin 2) (Fin 2) (LocalField v)) (hX : ∀ i j,localValuation v (X i j)≤WithZero.exp n) :
    ∀ i j,localValuation v (projectiveAdjoint g.unop X i j)≤WithZero.exp n := by
  have hY (i j : Fin 2) : localValuation v (((t:LocalField v) • X) i j)≤1 := by
    rw [Matrix.smul_apply,smul_eq_mul,map_mul,ht]
    exact (mul_le_mul' le_rfl (hX i j)).trans_eq (by rw [←WithZero.exp_add,neg_add_cancel,WithZero.exp_zero])
  have he := localQuarticU_adjoint_integral v g hg _ hY
  intro i j
  have hh := he i j
  rw [projectiveAdjoint_smul,Matrix.smul_apply,smul_eq_mul,map_mul,ht] at hh
  have ht0 : 0<WithZero.exp (-n) := zero_lt_iff.mpr WithZero.exp_ne_zero
  apply le_of_mul_le_mul_left (a:=WithZero.exp (-n)) ?_ ht0
  rwa [←WithZero.exp_add,neg_add_cancel,WithZero.exp_zero]

end SelmerRank
