import SelmerRank.QuarticArchTopology
import Mathlib.Data.Matrix.Basis

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField Topology BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

theorem projectiveAdjoint_continuous [TopologicalSpace F] [IsTopologicalRing F]
    (X : Matrix (Fin 2) (Fin 2) F) :
    Continuous (fun g : PGL(Fin 2,F)=>projectiveAdjoint g X) := by
  apply QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  change Continuous (fun g : GL (Fin 2) F=>projectiveAdjoint (ProjGenLinGroup.mk g) X)
  simp_rw [projectiveAdjoint_mk,glAdjoint]
  exact (Units.continuous_val.mul continuous_const).mul (Units.continuous_val.comp continuous_inv)

theorem projectiveAdjoint_eq_one_of_all (g : PGL(Fin 2,F))
    (h : ∀ X : Matrix (Fin 2) (Fin 2) F,projectiveAdjoint g X=X) : g=1 := by
  obtain ⟨a,rfl⟩ := ProjGenLinGroup.mk_surjective g
  change QuotientGroup.mk a=1
  apply (QuotientGroup.eq_one_iff a).mpr
  rw [Subgroup.mem_center_iff]
  intro b
  have he := h b.val
  rw [projectiveAdjoint_mk,glAdjoint] at he
  have he' := congrArg (· * a.val) he
  rw [Matrix.mul_assoc (a.val*b.val),show (a⁻¹).val*a.val=1 from a.inv_val,Matrix.mul_one] at he'
  apply Units.ext
  exact he'.symm

theorem projectiveAdjoint_eq_one_of_units (g : PGL(Fin 2,F))
    (h : ∀ i j : Fin 2,projectiveAdjoint g (Matrix.single i j 1)=Matrix.single i j 1) : g=1 := by
  apply projectiveAdjoint_eq_one_of_all
  intro X
  have he (i j : Fin 2) : projectiveAdjoint g (Matrix.single i j (X i j))=Matrix.single i j (X i j) := by
    have hs : Matrix.single i j (X i j)=X i j • Matrix.single i j 1 := by
      ext r s
      simp [Matrix.single_apply]
    rw [hs,projectiveAdjoint_smul,h]
  calc
    projectiveAdjoint g X=projectiveAdjoint g (∑ i,∑ j, Matrix.single i j (X i j)) :=
      congrArg (projectiveAdjoint g) (Matrix.matrix_eq_sum_single X)
    _ = ∑ i,∑ j,projectiveAdjoint g (Matrix.single i j (X i j)) := by
      simp only [projectiveAdjoint,glAdjoint,Matrix.mul_sum,Matrix.sum_mul]
    _ = X := by simp_rw [he]; exact Matrix.sum_sum_single _

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localQuarticU_adjoint_integral (g : LocalQuarticPGL v) (hg : g∈localQuarticU v)
    (X : Matrix (Fin 2) (Fin 2) (LocalField v)) (hX : ∀ i j,localValuation v (X i j)≤1) :
    ∀ i j,localValuation v (projectiveAdjoint g.unop X i j)≤1 := by
  have hm : g∈Set.range (localQuarticIntegralMap v) := by
    rw [localQuarticIntegralMap_range]
    exact hg
  obtain ⟨a,ha⟩ := hm
  rw [←ha]
  change ∀ i j,localValuation v (projectiveAdjoint
    (ProjGenLinGroup.mk (GeneralLinearGroup.map (LocalIntegers v).subtype a)) X i j)≤1
  rw [projectiveAdjoint_mk]
  let Y : Matrix (Fin 2) (Fin 2) (LocalIntegers v) := fun i j=>⟨X i j,hX i j⟩
  have he : glAdjoint (GeneralLinearGroup.map (LocalIntegers v).subtype a) X=
      (a.val*Y*(a⁻¹).val).map (LocalIntegers v).subtype := by
    simp only [glAdjoint,Matrix.map_mul,←map_inv]
    rfl
  rw [he]
  exact fun i j=>((a.val*Y*(a⁻¹).val) i j).property

end SelmerRank
