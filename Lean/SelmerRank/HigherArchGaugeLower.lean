import SelmerRank.HigherArchGaugePull
import SelmerRank.HigherArchGaugeTranslate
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

theorem gauge_translate_lower {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) (g : G)
    (hg : MeasurePreserving (· * g) μ μ) (p : Space d K → G)
    (hp : Measurable p) (U : Set (Space d K)) (hU : p '' U ∈ 𝓝 1)
    (c : ℝ≥0∞) (h : μ.restrict (p '' U) ≤ c • (volume.restrict U).map p) :
    (fun x => p x * g) '' U ∈ 𝓝 g ∧
      μ.restrict ((fun x => p x * g) '' U) ≤ c • (volume.restrict U).map (fun x => p x * g) := by
  constructor
  · have he : IsOpenMap (· * g) := (Homeomorph.mulRight g).isOpenMap
    have hn : (· * g) '' (p '' U) ∈ 𝓝 ((1:G)*g) := by
      apply he.nhds_le _
      change (· * g) ⁻¹' ((· * g) '' (p '' U)) ∈ 𝓝 1
      exact mem_of_superset hU (subset_preimage_image _ _)
    rw [one_mul,←Set.image_comp] at hn
    exact hn
  · have hh := Measure.map_mono h hg.measurable
    rw [Measure.map_smul _ hg.measurable.aemeasurable,Measure.map_map hg.measurable hp] at hh
    let e := (Homeomorph.mulRight g).toMeasurableEquiv
    have he := e.restrict_map μ (e '' (p '' U))
    rw [Set.preimage_image_eq _ e.injective,show μ.map e = μ from hg.map_eq] at he
    rw [←Set.image_comp] at he
    exact he.trans_le hh

theorem gauge_local_lower_four (η : ℝ≥0) (hη : 1 < η) (U₀ : Set (Space 18 K)) (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : Space 18 K), IsCompact U ∧ U ⊆ U₀ ∩ pointDomain torusFour K ∧
      pointFour '' U ∈ 𝓝 1 ∧
      (QuadricWeilBeta.gauge K).restrict (pointFour '' U) ≤ (η:ℝ≥0∞)^4 • (volume.restrict U).map pointFour := by
  obtain ⟨P,U,_,hn,_,hc,hu,hr,hpush,h⟩ := gauge_pull_four η hη U₀ hU₀
  exact ⟨U,hn,hc,hu,point_neighborhood_four P U hr (hu.trans inter_subset_right) h,hpush⟩
theorem gauge_local_lower_five (η : ℝ≥0) (hη : 1 < η) (U₀ : Set (Space 48 K)) (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : Space 48 K), IsCompact U ∧ U ⊆ U₀ ∩ pointDomain torusFive K ∧
      pointFive '' U ∈ 𝓝 1 ∧
      (PfaffianWeilBeta.gauge K).restrict (pointFive '' U) ≤ (η:ℝ≥0∞)^4 • (volume.restrict U).map pointFive := by
  obtain ⟨P,U,_,hn,_,hc,hu,hr,hpush,h⟩ := gauge_pull_five η hη U₀ hU₀
  exact ⟨U,hn,hc,hu,point_neighborhood_five P U hr (hu.trans inter_subset_right) h,hpush⟩

open QuadricWeilAdeles QuadricWeilTopology QuadricWeilMeasure QuadricWeilBeta in
theorem gauge_lower_chart_four (hW : WeilPGL2Input K) (g : QuadricWeilBeta.Arch K) (η : ℝ≥0)
    (hη : 1 < η) (U₀ : Set (Space 18 K)) (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : Space 18 K), IsCompact U ∧ U ⊆ U₀ ∩ pointDomain torusFour K ∧
      (fun x => pointFour x * g) '' U ∈ 𝓝 g ∧
      (gauge K).restrict ((fun x => pointFour x * g) '' U) ≤ (η:ℝ≥0∞)^4 • (volume.restrict U).map (fun x => pointFour x * g) := by
  let := group_borel_global (K:=K)
  let : (gauge K).IsInvInvariant := WeilBeta.archMeasure_inv (measure_eq (K:=K))
    factor_nonzero factor_finite (measure_inv hW) (quotientU K)
  let : (gauge K).IsHaarMeasure := gauge_haar hW
  obtain ⟨U,hU,hc,hs,hn,h⟩ := gauge_local_lower_four η hη U₀ hU₀
  exact ⟨U,hU,hc,hs,gauge_translate_lower _ g (gauge_right (gauge K) g)
    _ (point_four (K:=K)).2.2.1 U hn _ h⟩
open PfaffianWeilAdeles PfaffianWeilTopology PfaffianWeilFive PfaffianWeilBeta in
theorem gauge_lower_chart_five (hW : WeilPGL2Input K) (g : PfaffianWeilBeta.Arch K) (η : ℝ≥0)
    (hη : 1 < η) (U₀ : Set (Space 48 K)) (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : Space 48 K), IsCompact U ∧ U ⊆ U₀ ∩ pointDomain torusFive K ∧
      (fun x => pointFive x * g) '' U ∈ 𝓝 g ∧
      (gauge K).restrict ((fun x => pointFive x * g) '' U) ≤ (η:ℝ≥0∞)^4 • (volume.restrict U).map (fun x => pointFive x * g) := by
  let := group_borel_global (K:=K)
  let : (gauge K).IsInvInvariant := WeilBeta.archMeasure_inv (measure_factor (K:=K))
    factor_nonzero factor_finite (measure_inv hW) (quotientU K)
  let : (gauge K).IsHaarMeasure := gauge_haar hW
  obtain ⟨U,hU,hc,hs,hn,h⟩ := gauge_local_lower_five η hη U₀ hU₀
  exact ⟨U,hU,hc,hs,gauge_translate_lower _ g (gauge_right (gauge K) g)
    _ (point_five (K:=K)).2.2.1 U hn _ h⟩

end SelmerRank.HigherSiegel
