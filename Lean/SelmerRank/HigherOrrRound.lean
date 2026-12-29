import SelmerRank.HigherOrrResidues
import SelmerRank.HigherArchRing

/-! Simultaneous approximation of archimedean coordinates by an
algebraic integer, with a fixed bound independent of the coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel QuarticPoint
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K]

theorem orr_mixed_round (K : Type) [Field K] [NumberField K] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x : mixedSpace K, ∃ a : 𝓞 K,
      ‖x - mixedEmbedding K (a:K)‖ ≤ A := by
  let b := mixedEmbedding.latticeBasis K
  obtain ⟨r,hr⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_norm_le
  refine ⟨max 1 r,le_max_left _ _,fun x => ?_⟩
  let z := ZSpan.floor b x
  have hz : z.val ∈ mixedEmbedding.integerLattice K := (mem_span_latticeBasis K).mp z.property
  obtain ⟨a,ha⟩ := hz
  have h := hr _ (ZSpan.fract_mem_fundamentalDomain b x)
  rw [ZSpan.fract_apply,←show mixedEmbedding K (a:K) = z.val from ha] at h
  exact ⟨a,h.trans (le_max_right _ _)⟩

theorem orr_arch_round (K : Type) [Field K] [NumberField K] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ z : ∀ v : InfinitePlace K, v.Completion, ∃ a : 𝓞 K,
      ∀ v, ‖z v + algebraMap K v.Completion (a:K)‖ ≤ A := by
  obtain ⟨A,hA,h⟩ := orr_mixed_round K
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  refine ⟨A,hA,fun z => ?_⟩
  obtain ⟨a,ha⟩ := h (e z)
  refine ⟨-a,fun v => ?_⟩
  have hp : ‖archEval v (e z - mixedEmbedding K (a:K))‖ ≤ A := by
    rw [archEval_apply,archCompletionOfMixed_norm]
    rw [norm_eq_sup'_normAtPlace] at ha
    exact (Finset.le_sup' _ (Finset.mem_univ v)).trans ha
  rw [map_sub,archEval_apply,archEval_apply,archCompletionOfMixed_rational] at hp
  have hz : archCompletionOfMixed v (e z) = z v :=
    (archEval_apply v (e z)).symm.trans (congrFun (e.symm_apply_apply z) v)
  rw [hz] at hp
  change ‖z v + algebraMap K v.Completion (algebraMap (𝓞 K) K (-a))‖ ≤ A
  rw [map_neg,map_neg,←sub_eq_add_neg]
  exact hp

end SelmerRank.HigherRecord
