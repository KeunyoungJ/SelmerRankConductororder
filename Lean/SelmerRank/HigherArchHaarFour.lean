import SelmerRank.HigherArchHaar

/-! The two split tori and the quotient gauge reproduce the ordinary
archimedean matrix Haar measure. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open MeasureTheory Set NumberField
open scoped Classical ENNReal NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilAdeles (Torus Ordinary torusU ordinaryU)
open HigherWeilOrdinary (Infinite)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
variable {K : Type} [Field K] [NumberField K]

open QuadricWeilAdeles QuadricWeilCoords
theorem arch_integral_four (z : Input K) : ((coords sectionMap z).1.2 ∈ ordinaryU K 2 ∧
    (coords sectionMap z).2.2 ∈ ordinaryU K 4) ↔
    z.1.2 ∈ torusU K ∧ z.2.1.2 ∈ quotientU K ∧ z.2.2.2 ∈ torusU K := by
  apply integral_iff (I := FinitePrime K)
  intro v
  let s := QuadricWeilSection.section_integral v
  change (QuadricWeilCoords.placeCoords (z.1.2 v,s.choose (z.2.1.2 v),z.2.2.2 v)
    ∈ QuadricWeilLocal.pair v) ↔ _
  have h := QuadricWeilLocal.coordinates_integral v s.choose s.choose_spec.2.1 s.choose_spec.2.2
    (z.1.2 v) (z.2.1.2 v) (z.2.2.2 v)
  rw [QuadricWeilGroup.coordinates_apply] at h
  exact h

theorem arch_eval_four (z : Input K) :
    archCoordinates (coords sectionMap) (z.1.1,z.2.1.1,z.2.2.1) =
      ((coords sectionMap z).1.1,(coords sectionMap z).2.1) := by
  apply Prod.ext
  · funext v
    rfl
  · funext v
    rfl

theorem arch_preserving_four :
    MeasurePreserving (archCoordinates (coords (sectionMap (K:=K))))
      ((PfaffianWeilTorus.archMeasure K).prod ((QuadricWeilBeta.gauge K).prod
        (PfaffianWeilTorus.archMeasure K)))
      ((HigherWeilOrdinary.archMeasure K 2).prod (HigherWeilOrdinary.archMeasure K 4)) :=
  arch_preserving (coords sectionMap) (QuadricWeilMeasure.mixedMeasure K) (quotientU K)
    (QuadricWeilMeasure.mixed_preserving sectionMap sectionMap_right embedding)
    arch_integral_four arch_eval_four

end SelmerRank.HigherSiegel
