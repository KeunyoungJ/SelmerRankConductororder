import SelmerRank.PfaffianWeilCoords
import SelmerRank.PfaffianWeilDiscrete

/-! The normalized covolume of the actual adelic level-five group. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4000
set_option Elab.async false
noncomputable section
open Matrix NumberField Set MeasureTheory
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank.PfaffianWeilFive
open PfaffianWeilGroup PfaffianWeilAdeles PfaffianWeilTransport PfaffianWeilMeasure
open PfaffianWeilCoords PfaffianWeilDiscrete
open QuarticPoint (WeilPGL2Input)
open WeilExtension (RightDomain)

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

def mixedMeasure (K : Type) [Field K] [NumberField K] : Measure (PGroup K) :=
  mixed sectionMap sectionMap_right embedding

def measure (K : Type) [Field K] [NumberField K] : Measure (PGroup K) :=
  normalized sectionMap sectionMap_right embedding

def domain (K : Type) [Field K] [NumberField K] : Set (PGroup K) := (domain_exists K).choose

theorem domain_measurable : MeasurableSet (domain K) := (domain_exists K).choose_spec.1

theorem domain_exact : RightDomain (δGroup K) (domain K) := (domain_exists K).choose_spec.2

theorem coords_preserving :
    MeasurePreserving (coords (sectionMap (K:=K)))
      ((PfaffianWeilTorus.measure K).prod ((mixedMeasure K).prod (PfaffianWeilTorus.measure K)))
      (ambient K) :=
  mixed_preserving sectionMap sectionMap_right embedding

theorem measure_eq : measure K =
    ((ENNReal.ofReal (HigherWeilFinite.localProduct K 5))^2 / CubicWeilUnfold.scalar K ^ 48)
      • mixedMeasure K := rfl

theorem measure_five (hW : WeilPGL2Input K) {D : Set (PGroup K)} (hD : MeasurableSet D)
    (hd : RightDomain (δGroup K) D) : measure K D = 5 :=
  normalized_five sectionMap sectionMap_right embedding hW hD hd

def covolume (K : Type) [Field K] [NumberField K] : ℝ≥0∞ := measure K (domain K)

theorem covolume_five (hW : WeilPGL2Input K) : covolume K = 5 :=
  measure_five hW domain_measurable domain_exact

end SelmerRank.PfaffianWeilFive
