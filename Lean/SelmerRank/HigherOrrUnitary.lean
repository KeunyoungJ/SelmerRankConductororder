import SelmerRank.HigherOrrInput
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary

/-! The full orthogonal or unitary compact group at each infinite place. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open InfinitePlace HigherSiegel QuarticArchChart
attribute [local instance] QuarticPGLChart.completionNormed completionProper
variable {K : Type} [Field K] (v : InfinitePlace K) (n : ℕ)

def orrUnitary : Submonoid (Matrix (Fin n) (Fin n) v.Completion) :=
  (Matrix.unitaryGroup (Fin n) ℂ).comap (Completion.extensionEmbedding v).mapMatrix.toMonoidHom

def orrUnitaryGroup : Subgroup (GL (Fin n) v.Completion) := (orrUnitary v n).units

theorem orr_unitary_mem (g : GL (Fin n) v.Completion) :
    g ∈ orrUnitaryGroup v n ↔
      (Completion.extensionEmbedding v).mapMatrix g.val ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  let e := Completion.extensionEmbedding v
  rw [orrUnitaryGroup,Submonoid.mem_units_iff]
  change (e.mapMatrix g.val ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
    e.mapMatrix (g⁻¹).val ∈ Matrix.unitaryGroup (Fin n) ℂ) ↔ _
  refine and_iff_left_of_imp (fun h => ?_)
  have he : e.mapMatrix (g⁻¹).val = star (e.mapMatrix g.val) :=
    left_inv_eq_right_inv (by rw [←map_mul,show (g⁻¹).val*g.val = 1 from g.inv_val,map_one]) (Unitary.mul_star_self_of_mem h)
  rw [he]
  exact Unitary.star_mem h


theorem orr_unitary_norm (g : GL (Fin n) v.Completion) (hg : g ∈ orrUnitaryGroup v n)
    (i j : Fin n) : ‖(g⁻¹).val i j‖ = ‖g.val j i‖ := by
  let e := Completion.extensionEmbedding v
  have h := (orr_unitary_mem v n g).mp hg
  have he : e.mapMatrix (g⁻¹).val = star (e.mapMatrix g.val) :=
    left_inv_eq_right_inv (by rw [←map_mul,show (g⁻¹).val*g.val = 1 from g.inv_val,map_one])
      (Unitary.mul_star_self_of_mem h)
  have h' := congrArg (fun A => ‖A i j‖) he
  rw [Matrix.star_eq_conjTranspose,conjTranspose_apply,norm_star] at h'
  change ‖e ((g⁻¹).val i j)‖ = ‖e (g.val j i)‖ at h'
  rw [(Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _,
    (Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _] at h'
  exact h'

theorem orr_unitary_compact : IsCompact (orrUnitaryGroup v n : Set (GL (Fin n) v.Completion)) := by
  apply Submonoid.units_isCompact
  let e := Completion.extensionEmbedding v
  let A := Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n =>
    Metric.closedBall (0:v.Completion) 1))
  have hA : IsCompact A := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hc : Continuous (fun x : Matrix (Fin n) (Fin n) v.Completion => e.mapMatrix x) :=
    continuous_matrix fun i j => (Completion.isometry_extensionEmbedding v).continuous.comp
      ((continuous_apply j).comp (continuous_apply i))
  apply (hA.image (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))).of_isClosed_subset
    (isClosed_unitary.preimage hc)
  intro g hg
  refine ⟨fun i j => g i j,fun i _ j _ => ?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have h := entry_norm_bound_of_unitary (show e.mapMatrix g ∈ Matrix.unitaryGroup (Fin n) ℂ from hg) i j
  change ‖e (g i j)‖ ≤ 1 at h
  rw [(Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _] at h
  exact h

theorem orr_phase_mem (t : v.Completionˣ) (ht : ‖t.val‖ = 1) :
    phaseBlock n t ∈ orrUnitaryGroup v (n+1) := by
  rw [orr_unitary_mem]
  let e := Completion.extensionEmbedding v
  change (diagonal (fun i : Fin (n+1) => if i = 0 then t.val else 1)).map e ∈ _
  rw [diagonal_map (map_zero e),diagonal_mem_unitary,Pi.mem_unitary_iff]
  intro i
  rw [Unitary.mem_iff]
  dsimp
  split
  · have hn : ‖e t.val‖ = 1 := (Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero _) _ |>.trans ht
    rw [Complex.conj_mul',Complex.mul_conj',hn]
    norm_num
  · simp

end SelmerRank.HigherRecord
