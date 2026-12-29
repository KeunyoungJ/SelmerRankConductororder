import SelmerRank.PfaffianWeilHaar
import SelmerRank.WeilGroupCovolume

/-! Haar measure and the covolume of the rational diagonal in the level-five
adelic group, with the quotient normalization from the two idèle factors. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank.PfaffianWeilFive
open PfaffianWeilAdeles PfaffianWeilTransport PfaffianWeilTopology PfaffianWeilDiscrete
open QuarticPoint (WeilPGL2Input)

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

def adelicCovolume (K : Type) [Field K] [NumberField K] : ℝ≥0∞ :=
  MeasureTheory.covolume (δGroup K).range (PfaffianWeilAdeles.Group K) (measure K)

theorem haar_and_covolume (hW : WeilPGL2Input K) :
    (measure K).IsHaarMeasure ∧ adelicCovolume K = 5 := by
  let := group_borel_global (K:=K)
  let := (diagonal (K:=K)).2
  exact WeilGroupCovolume.haar_and_covolume (δGroup K) (measure K) diagonal.1 (measure_left hW)
    (c:=5) (by norm_num) (by finiteness) (measure_five_left hW)

theorem measure_haar (hW : WeilPGL2Input K) : (measure K).IsHaarMeasure :=
  (haar_and_covolume hW).1

theorem measure_inv_invariant (hW : WeilPGL2Input K) : (measure K).IsInvInvariant :=
  ⟨(measure_inv hW).map_eq⟩

theorem measure_right_invariant (K : Type) [Field K] [NumberField K] :
    (measure K).IsMulRightInvariant := ⟨fun a => (measure_right a).map_eq⟩

theorem adelicCovolume_five (hW : WeilPGL2Input K) : adelicCovolume K = 5 :=
  (haar_and_covolume hW).2

theorem adelicCovolume_eq (hW : WeilPGL2Input K) : adelicCovolume K = covolume K :=
  (adelicCovolume_five hW).trans (covolume_five hW).symm

theorem fundamental_mass (hW : WeilPGL2Input K) {D : Set (PfaffianWeilAdeles.Group K)}
    (hD : IsFundamentalDomain (δGroup K).range D (measure K)) : measure K D = 5 := by
  let := group_borel_global (K:=K)
  let := (diagonal (K:=K)).2
  let : Countable (δGroup K).range := countable_of_Lindelof_of_discrete
  let := measure_haar hW
  exact (hD.covolume_eq_volume _).symm.trans (adelicCovolume_five hW)

end SelmerRank.PfaffianWeilFive
