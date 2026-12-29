import SelmerRank.HigherArchInputLift

/-! Transport the quotient and torus measures into the ordered
span/congruence pair of matrix rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K]

abbrev TorusArch (K : Type) [Field K] [NumberField K] := PfaffianWeilTorus.Arch K

open QuadricWeilAdeles QuadricWeilCoords in
def borelRowsFour (x : TorusArch K × QuadricWeilBeta.Arch K × TorusArch K) :
    CubicWeilUnfold.Arch 2 K × CubicWeilUnfold.Arch 4 K :=
  Prod.map HigherWeilOrdinary.rows HigherWeilOrdinary.rows (archCoordinates (coords sectionMap) x)

open PfaffianWeilAdeles PfaffianWeilTransport PfaffianWeilCoords in
def borelRowsFive (x : TorusArch K × PfaffianWeilBeta.Arch K × TorusArch K) :
    CubicWeilUnfold.Arch 5 K × CubicWeilUnfold.Arch 5 K :=
  Prod.swap (Prod.map HigherWeilOrdinary.rows HigherWeilOrdinary.rows (archCoordinates (coords sectionMap) x))

theorem borel_four_preserving :
    MeasurePreserving (borelRowsFour (K:=K))
      ((PfaffianWeilTorus.archMeasure K).prod ((QuadricWeilBeta.gauge K).prod
        (PfaffianWeilTorus.archMeasure K)))
      ((CubicWeilArch.archGauge K 2).prod (CubicWeilArch.archGauge K 4)) := by
  let : SFinite (CubicWeilArch.archGauge K 4) := by
    let (v : InfinitePlace K) : SigmaFinite (CubicWeilArch.gauge 4 v.mult (mixedPlaceVolume v)) :=
      SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
    unfold CubicWeilArch.archGauge
    infer_instance
  exact ((HigherWeilOrdinary.rows_preserving (by decide : 0 < 2)).prod
    (HigherWeilOrdinary.rows_preserving (by decide : 0 < 4))).comp arch_preserving_four

theorem borel_five_preserving :
    MeasurePreserving (borelRowsFive (K:=K))
      ((PfaffianWeilTorus.archMeasure K).prod ((PfaffianWeilBeta.gauge K).prod
        (PfaffianWeilTorus.archMeasure K)))
      ((CubicWeilArch.archGauge K 5).prod (CubicWeilArch.archGauge K 5)) := by
  let : SFinite (CubicWeilArch.archGauge K 5) := by
    let (v : InfinitePlace K) : SigmaFinite (CubicWeilArch.gauge 5 v.mult (mixedPlaceVolume v)) :=
      SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
    unfold CubicWeilArch.archGauge
    infer_instance
  exact Measure.measurePreserving_swap.comp (((HigherWeilOrdinary.rows_preserving (by decide : 0 < 5)).prod
    (HigherWeilOrdinary.rows_preserving (by decide : 0 < 5))).comp arch_preserving_five)

end SelmerRank.HigherSiegel
