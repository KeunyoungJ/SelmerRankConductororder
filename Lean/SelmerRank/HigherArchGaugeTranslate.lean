import SelmerRank.HigherArchPointNeighborhood

/-! Right translation of the local quotient charts preserves the gauge. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

theorem gauge_right {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (g : G) :
    MeasurePreserving (· * g) μ μ := by
  have h := (Measure.measurePreserving_mul_right_inv μ g⁻¹).comp (Measure.measurePreserving_inv μ)
  simpa [Function.comp_def] using h

theorem gauge_translate {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [IsTopologicalGroup G] (μ : Measure G) (g : G)
    (hg : MeasurePreserving (· * g) μ μ) (p : Space d K → G)
    (hp : Measurable p) (U : Set (Space d K)) (hU : p '' U ∈ 𝓝 1)
    (c : ℝ≥0∞) (h : (volume.restrict U).map p ≤ c • μ) :
    (fun x => p x * g) '' U ∈ 𝓝 g ∧
      (volume.restrict U).map (fun x => p x * g) ≤ c • μ := by
  constructor
  · have he : IsOpenMap (· * g) := (Homeomorph.mulRight g).isOpenMap
    have hn : (· * g) '' (p '' U) ∈ 𝓝 ((1:G)*g) := by
      apply he.nhds_le _
      change (· * g) ⁻¹' ((· * g) '' (p '' U)) ∈ 𝓝 1
      exact mem_of_superset hU (subset_preimage_image _ _)
    rw [one_mul,←Set.image_comp] at hn
    exact hn
  · have hh := Measure.map_mono h hg.measurable
    rw [Measure.map_map hg.measurable hp,Measure.map_smul _ hg.measurable.aemeasurable,hg.map_eq] at hh
    exact hh

open QuadricWeilAdeles QuadricWeilTopology QuadricWeilMeasure QuadricWeilBeta in
theorem gauge_chart_four (hW : WeilPGL2Input K) (g : QuadricWeilBeta.Arch K) (η : ℝ≥0)
    (hη : 1 < η) (U₀ : Set (Space 18 K)) (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : Space 18 K), IsCompact U ∧ U ⊆ U₀ ∩ pointDomain torusFour K ∧
      (fun x => pointFour x * g) '' U ∈ 𝓝 g ∧
      (volume.restrict U).map (fun x => pointFour x * g) ≤ (η:ℝ≥0∞)^4 • gauge K := by
  let := group_borel_global (K:=K)
  let : (gauge K).IsInvInvariant := WeilBeta.archMeasure_inv (measure_eq (K:=K))
    factor_nonzero factor_finite (measure_inv hW) (quotientU K)
  let : (gauge K).IsHaarMeasure := gauge_haar hW
  obtain ⟨U,hU,hc,hs,hn,h⟩ := gauge_local_four η hη U₀ hU₀
  exact ⟨U,hU,hc,hs,gauge_translate _ g (gauge_right (gauge K) g)
    _ (point_four (K:=K)).2.2.1 U hn _ h⟩
open PfaffianWeilAdeles PfaffianWeilTopology PfaffianWeilFive PfaffianWeilBeta in
theorem gauge_chart_five (hW : WeilPGL2Input K) (g : PfaffianWeilBeta.Arch K) (η : ℝ≥0)
    (hη : 1 < η) (U₀ : Set (Space 48 K)) (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : Space 48 K), IsCompact U ∧ U ⊆ U₀ ∩ pointDomain torusFive K ∧
      (fun x => pointFive x * g) '' U ∈ 𝓝 g ∧
      (volume.restrict U).map (fun x => pointFive x * g) ≤ (η:ℝ≥0∞)^4 • gauge K := by
  let := group_borel_global (K:=K)
  let : (gauge K).IsInvInvariant := WeilBeta.archMeasure_inv (measure_factor (K:=K))
    factor_nonzero factor_finite (measure_inv hW) (quotientU K)
  let : (gauge K).IsHaarMeasure := gauge_haar hW
  obtain ⟨U,hU,hc,hs,hn,h⟩ := gauge_local_five η hη U₀ hU₀
  exact ⟨U,hU,hc,hs,gauge_translate _ g (gauge_right (gauge K) g)
    _ (point_five (K:=K)).2.2.1 U hn _ h⟩

end SelmerRank.HigherSiegel
