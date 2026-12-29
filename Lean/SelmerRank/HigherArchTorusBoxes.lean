import SelmerRank.HigherArchInputRect
import SelmerRank.HigherArchTorusImage

/-! A regular compact rectangle inside a prescribed chart neighborhood. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

theorem regular_torus_nhds :
    {a : mixedSpace K | CubicWeilUnit.Regular (mixedTuple a)} ∈ 𝓝 1 := by
  apply Filter.eventually_all.mpr
  intro v
  have h : Continuous (fun a : mixedSpace K => mixedTuple a v) :=
    (continuous_apply v).comp mixedTuple_continuous
  exact h.continuousAt.eventually_ne (by simp [mixedTuple,archCompletionOfMixed])

theorem input_box_nhds (P B : Set (mixedSpace K)) (U : Set (Space d K))
    (hP : P ∈ 𝓝 1) (hB : B ∈ 𝓝 1) (hU : U ∈ 𝓝 0) :
    inputBox P B U ∈ 𝓝 (mixedBase K d) := by
  have h : Continuous (axisSource K d) := by
    apply Continuous.prodMk
    · exact continuous_pi fun i => continuous_apply (Sum.inl i : Axis d)
    · exact (continuous_apply (Sum.inr 0 : Axis d)).prodMk (continuous_apply (Sum.inr 1 : Axis d))
  exact h.continuousAt (prod_mem_nhds hU (prod_mem_nhds hP hB))

theorem torus_boxes (V : Set (Axis d → mixedSpace K)) (hV : V ∈ 𝓝 (mixedBase K d))
    (U₀ : Set (Space d K)) (hU₀ : U₀ ∈ 𝓝 0) (T : Set (mixedSpace K)) (hT : T ∈ 𝓝 1) :
    ∃ P : Set (mixedSpace K), ∃ U : Set (Space d K),
      P ∈ 𝓝 1 ∧ U ∈ 𝓝 0 ∧ IsCompact P ∧ IsCompact U ∧
      U ⊆ U₀ ∧ P ⊆ T ∧ inputBox P P U ⊆ V := by
  let f := fun z : Space d K × ArchPair K => Sum.elim z.1 ![z.2.1,z.2.2]
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => fin_cases i
               · exact continuous_snd.fst
               · exact continuous_snd.snd
  have hz : f (0,(1,1)) = mixedBase K d := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  have hv : f ⁻¹' V ∈ 𝓝 ((0 : Space d K),(1,1)) := hf.continuousAt (hz.symm ▸ hV)
  obtain ⟨A,hA,B,hB,he⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨P₁,h₁,P₂,h₂,hp⟩ := mem_nhds_prod_iff.mp hB
  obtain ⟨P,hpn,hps,hpc⟩ := local_compact_nhds (inter_mem hT (inter_mem h₁ h₂))
  obtain ⟨U,hun,hus,huc⟩ := local_compact_nhds (inter_mem hU₀ hA)
  refine ⟨P,U,hpn,hun,hpc,huc,hus.trans inter_subset_left,hps.trans inter_subset_left,?_⟩
  intro x hx
  have h := he (show axisSource K d x ∈ A ×ˢ B from
    ⟨(hus hx.1).2,hp ⟨(hps hx.2.1).2.1,(hps hx.2.2).2.2⟩⟩)
  have eq : f (axisSource K d x) = x := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  exact eq ▸ h

end SelmerRank.HigherSiegel
