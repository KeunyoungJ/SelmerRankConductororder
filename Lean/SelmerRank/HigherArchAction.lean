import SelmerRank.WeilPairAction
import SelmerRank.PfaffianChartLinear
import SelmerRank.QuadricChartLinear
import SelmerRank.QuadricWeilBeta
import SelmerRank.PfaffianWeilBeta

/-! Continuous action matrices on the actual quotient groups and a uniform
bound on translates by a compact family. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix NumberField Set
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open WeilPairAction
variable {F N G : Type} [Field F] [Group N] [Group G] {m n k d : ℕ}
    (C : Chart F N G m n k d)

def matrix (g : G) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j => C.act g (Pi.single j 1) i

theorem matrix_apply (L : Mat m F → Mat n F → Matrix (Fin d) (Fin d) F)
    (hL : ∀ s t x, L s t *ᵥ x = C.transform x s t) (g : G) :
    matrix C g = L (C.span (C.inverseLift g)) (C.quad (C.inverseLift g)) := by
  apply Matrix.ext
  intro i j
  change C.act g (Pi.single j 1) i = _
  rw [Chart.act,←hL,mulVec_single_one]
  rfl

theorem matrix_act (L : Mat m F → Mat n F → Matrix (Fin d) (Fin d) F)
    (hL : ∀ s t x, L s t *ᵥ x = C.transform x s t) (g : G) (x : Fin d → F) :
    matrix C g *ᵥ x = C.act g x := by
  rw [matrix_apply C L hL,hL]
  rfl

theorem matrix_continuous [TopologicalSpace F] [IsTopologicalRing F]
    [TopologicalSpace N] [TopologicalSpace G] [IsTopologicalGroup G]
    (L : Mat m F → Mat n F → Matrix (Fin d) (Fin d) F)
    (hL : ∀ s t x, L s t *ᵥ x = C.transform x s t)
    (h : Continuous (fun x => L (C.span x) (C.quad x)))
    (hq : Topology.IsQuotientMap C.project) :
    Continuous (matrix C) := by
  suffices he : Continuous (fun g => matrix C g⁻¹) by
    simpa only [Function.comp_def,inv_inv] using he.comp continuous_inv
  apply hq.continuous_iff.mpr
  have e : ((fun g => matrix C g⁻¹) ∘ C.project) = fun x => L (C.span x) (C.quad x) := by
    funext x
    apply Matrix.ext
    intro i j
    change C.act (C.project x)⁻¹ (Pi.single j 1) i = _
    rw [Chart.act_project,←hL,mulVec_single_one]
    rfl
  rw [e]
  exact h

theorem action_continuous [TopologicalSpace F] [IsTopologicalRing F]
    {E : Type} [TopologicalSpace E] (g : E → Mat m F) (h : E → Mat n F)
    (hg : Continuous g) (hh : Continuous h) (A : Fin m → Mat n F)
    (i : Fin m) (j l : Fin n) : Continuous (fun x => matrixSpanPolynomial A (g x) (h x) i j l) := by
  simp only [matrixSpanPolynomial,Matrix.mul_apply,transpose_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply continuous_finsetSum
  intro b _
  apply Continuous.mul _ ((continuous_apply l).comp ((continuous_apply b).comp hh))
  apply continuous_finsetSum
  intro a _
  apply Continuous.mul ((continuous_apply j).comp ((continuous_apply a).comp hh))
  apply continuous_finsetSum
  intro s _
  exact (((continuous_apply i).comp ((continuous_apply s).comp hg))).mul continuous_const

theorem four_matrix [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (matrix (four F)) := by
  apply matrix_continuous (four F) quadricActionMatrix (fun g h x => quadricActionMatrix_field x g h)
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact action_continuous _ _ (Units.continuous_val.comp continuous_subtype_val.fst)
      (Units.continuous_val.comp continuous_subtype_val.snd) _ _ _ _
  · exact QuotientGroup.isQuotientMap_mk _

theorem five_matrix [TopologicalSpace F] [IsTopologicalRing F] [CharZero F] :
    Continuous (matrix (five F)) := by
  apply matrix_continuous (five F) pfaffianActionMatrix (fun g h x => pfaffianActionMatrix_field x g h)
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact action_continuous _ _ (Units.continuous_val.comp continuous_subtype_val.snd)
      (Units.continuous_val.comp continuous_subtype_val.fst) _ _ _ _
  · exact QuotientGroup.isQuotientMap_mk _

end SelmerRank.HigherSiegel
