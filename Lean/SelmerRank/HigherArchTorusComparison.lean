import SelmerRank.HigherArchTorusReverse
import SelmerRank.HigherArchTorusLower
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

theorem torus_image_ge {G : Type} [MeasurableSpace G]
    (Q : TorusFormula d m n) (μ : Measure G) [SFinite μ]
    (Y : TorusArch K × G × TorusArch K → CubicWeilUnfold.Arch m K × CubicWeilUnfold.Arch n K)
    (hY : MeasurePreserving Y ((PfaffianWeilTorus.archMeasure K).prod
      (μ.prod (PfaffianWeilTorus.archMeasure K))) ((CubicWeilArch.archGauge K m).prod
        (CubicWeilArch.archGauge K n))) (p : Space d K → G)
    (U : Set (Space d K)) (P B : Set (mixedSpace K)) (E : Set G)
    (hP : MeasurableSet P) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hp : ∀ a ∈ P, CubicWeilUnit.Regular (mixedTuple a))
    (hb : ∀ b ∈ B, CubicWeilUnit.Regular (mixedTuple b))
    (hF : MeasurableSet ((fun x : mixedSpace K × Space d K × mixedSpace K =>
      inputRows Q x.1 x.2.1 x.2.2) '' (P ×ˢ (U ×ˢ B))))
    (hu : E ⊆ p '' U)
    (h : ∀ a t, t ∈ U → ∃ c, ∀ b, Y (a,p t,c*b) = unitRows Q (a,t,b)) :
    ((CubicWeilArch.archGauge K m).prod (CubicWeilArch.archGauge K n))
      ((fun x : mixedSpace K × Space d K × mixedSpace K =>
        inputRows Q x.1 x.2.1 x.2.2) '' (P ×ˢ (U ×ˢ B))) ≥
      CubicWeilArch.archCentral K (mixedTuple '' P) * (μ E * CubicWeilArch.archCentral K (mixedTuple '' B)) := by
  have he : MeasurableEmbedding (mixedTuple (K:=K)) :=
    mixedTuple_continuous.measurable.measurableEmbedding mixedTuple_injective
  rw [←unit_rows_image Q P B U hp hb] at hF ⊢
  rw [←torus_val_image P hP,←torus_val_image B hB]
  exact torus_image_lower _ _ _ _ hY PfaffianWeilTorus.arch_mul_preserving _ p U _ _ E
    (PfaffianWeilTorus.val_measurable (he.measurableSet_image.mpr hP))
    (PfaffianWeilTorus.val_measurable (he.measurableSet_image.mpr hB)) hE hF hu h
end SelmerRank.HigherSiegel
