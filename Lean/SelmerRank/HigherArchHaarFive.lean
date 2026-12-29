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

open PfaffianWeilAdeles PfaffianWeilTransport PfaffianWeilCoords
theorem arch_integral_five (z : Input K) : ((coords sectionMap z).1.2 ∈ ordinaryU K 5 ∧
    (coords sectionMap z).2.2 ∈ ordinaryU K 5) ↔
    z.1.2 ∈ torusU K ∧ z.2.1.2 ∈ quotientU K ∧ z.2.2.2 ∈ torusU K := by
  apply integral_iff (I := FinitePrime K)
  intro v
  let s := PfaffianWeilSection.section_integral v
  change (PfaffianWeilCoords.placeCoords (z.1.2 v,s.choose (z.2.1.2 v),z.2.2.2 v)
    ∈ PfaffianWeilLocal.pair v) ↔ _
  have h := PfaffianWeilLocal.coordinates_integral v s.choose s.choose_spec.2.1 s.choose_spec.2.2
    (z.1.2 v) (z.2.1.2 v) (z.2.2.2 v)
  rw [PfaffianWeilGroup.coordinates_apply] at h
  exact h

theorem arch_eval_five (z : Input K) :
    archCoordinates (coords sectionMap) (z.1.1,z.2.1.1,z.2.2.1) =
      ((coords sectionMap z).1.1,(coords sectionMap z).2.1) := by
  apply Prod.ext
  · funext v
    rfl
  · funext v
    rfl

theorem arch_preserving_five :
    MeasurePreserving (archCoordinates (coords (sectionMap (K:=K))))
      ((PfaffianWeilTorus.archMeasure K).prod ((PfaffianWeilBeta.gauge K).prod
        (PfaffianWeilTorus.archMeasure K)))
      ((HigherWeilOrdinary.archMeasure K 5).prod (HigherWeilOrdinary.archMeasure K 5)) :=
  arch_preserving (coords sectionMap) (PfaffianWeilFive.mixedMeasure K) (quotientU K)
    PfaffianWeilFive.coords_preserving
    arch_integral_five arch_eval_five

end SelmerRank.HigherSiegel

