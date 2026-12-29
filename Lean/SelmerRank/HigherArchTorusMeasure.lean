import SelmerRank.HigherArchDensity

/-! Additive torus coordinates and their compatibility with the fixed
normalized archimedean volume. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart CubicWeilArch CubicWeilUnfold
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K]

theorem mixedTuple_preserving :
    MeasurePreserving (mixedTuple (K:=K)) volume (Measure.pi (fun v => mixedPlaceVolume v)) := by
  refine ⟨mixedTuple_measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply mixedTuple_measurable (MeasurableSet.univ_pi hS)]
  exact mixedTuple_volume_rect _ hS

omit [NumberField K] in
theorem mixedTuple_continuous : Continuous (mixedTuple (K:=K)) := by
  apply continuous_pi
  intro v
  unfold mixedTuple archCompletionOfMixed
  split
  · rename_i h
    exact (Completion.isometryEquivRealOfIsReal h).symm.isometry_toFun.continuous.comp
      ((continuous_apply _).comp continuous_fst)
  · rename_i h
    exact (Completion.isometryEquivComplexOfIsComplex
      (not_isReal_iff_isComplex.mp h)).symm.isometry_toFun.continuous.comp
      ((continuous_apply _).comp continuous_snd)


theorem mixedTuple_injective : Function.Injective (mixedTuple (K:=K)) := by
  intro x y h
  exact archCompletionOfMixed_ext (congrFun h)

theorem mixedTuple_image (P : Set (mixedSpace K)) :
    (Measure.pi (fun v => mixedPlaceVolume v)) (mixedTuple '' P) = volume P := by
  have he : MeasurableEmbedding (mixedTuple (K:=K)) :=
    mixedTuple_continuous.measurable.measurableEmbedding mixedTuple_injective
  rw [←mixedTuple_preserving.map_eq,he.map_apply,Set.preimage_image_eq _ mixedTuple_injective]

theorem torus_val_image (P : Set (mixedSpace K)) (hP : MeasurableSet P) :
    PfaffianWeilTorus.archMeasure K (PfaffianWeilTorus.val ⁻¹' (mixedTuple '' P)) =
      archCentral K (mixedTuple '' P) := by
  have he : MeasurableEmbedding (mixedTuple (K:=K)) :=
    mixedTuple_continuous.measurable.measurableEmbedding mixedTuple_injective
  exact PfaffianWeilTorus.val_preserving.measure_preimage
    (he.measurableSet_image.mpr hP).nullMeasurableSet


theorem torus_upper (η : ℝ≥0∞) (hη : 1 < η) :
    ∃ U ∈ 𝓝 (1 : mixedSpace K), ∀ P ⊆ U, MeasurableSet P →
      PfaffianWeilTorus.archMeasure K (PfaffianWeilTorus.val ⁻¹' (mixedTuple '' P)) ≤ η * volume P := by
  have hc : mixedTuple (K:=K) 1 = 1 := by
    funext v
    simp [mixedTuple,archCompletionOfMixed]
  have ht := torus_density_tendsto (K:=K)
  have h := ht.eventually (eventually_le_nhds hη)
  refine ⟨mixedTuple ⁻¹' {x | torusDensity x ≤ η}, mixedTuple_continuous.continuousAt
    (hc.symm ▸ h),fun P hP hm => ?_⟩
  have he : MeasurableEmbedding (mixedTuple (K:=K)) :=
    mixedTuple_continuous.measurable.measurableEmbedding mixedTuple_injective
  rw [torus_val_image P hm,torus_density_eq,←mixedTuple_image]
  exact density_upper _ _ _ (he.measurableSet_image.mpr hm) _ (by
    rintro _ ⟨x,hx,rfl⟩
    exact hP hx)

end SelmerRank.HigherSiegel
