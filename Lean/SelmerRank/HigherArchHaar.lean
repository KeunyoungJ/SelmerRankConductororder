import SelmerRank.HigherArchMeasure

/-! The two split tori and the quotient gauge reproduce the ordinary
archimedean matrix Haar measure. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Set NumberField
open scoped Classical ENNReal NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilAdeles (Torus Ordinary torusU ordinaryU)
open HigherWeilOrdinary (Infinite)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
variable {K : Type} [Field K] [NumberField K]

def archCoordinates {A B : Type} [One B] {m n : ℕ} (f : Torus K × (A × B) × Torus K → Ordinary K m × Ordinary K n)
    (z : PfaffianWeilTorus.Arch K × A × PfaffianWeilTorus.Arch K) :
    Infinite K m × Infinite K n :=
  let y := f ((z.1,1),(z.2.1,1),(z.2.2,1))
  (y.1.1,y.2.1)


theorem arch_preserving {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [Group B] {m n : ℕ}
    (f : Torus K × (A × B) × Torus K → Ordinary K m × Ordinary K n)
    (μ : Measure (A × B)) [SFinite μ] (U : Subgroup B)
    (hf : MeasurePreserving f ((PfaffianWeilTorus.measure K).prod
      (μ.prod (PfaffianWeilTorus.measure K)))
      ((HigherWeilOrdinary.measure K m).prod (HigherWeilOrdinary.measure K n)))
    (hd : ∀ z, ((f z).1.2 ∈ ordinaryU K m ∧ (f z).2.2 ∈ ordinaryU K n) ↔
      z.1.2 ∈ torusU K ∧ z.2.1.2 ∈ U ∧ z.2.2.2 ∈ torusU K)
    (he : ∀ z, archCoordinates f (z.1.1,z.2.1.1,z.2.2.1) = ((f z).1.1,(f z).2.1)) :
    MeasurePreserving (archCoordinates f) ((PfaffianWeilTorus.archMeasure K).prod
      ((WeilBeta.archMeasure μ U).prod (PfaffianWeilTorus.archMeasure K)))
      ((HigherWeilOrdinary.archMeasure K m).prod (HigherWeilOrdinary.archMeasure K n)) := by
  let : SFinite (WeilBeta.archMeasure μ U) := by unfold WeilBeta.archMeasure; infer_instance
  have hp := finite_slice (PfaffianWeilTorus.archMeasure K) (PfaffianWeilTorus.finiteHaar K)
    PfaffianWeilTorus.finiteHaar_self
  have hq : MeasurePreserving Prod.fst (μ.restrict (Prod.snd ⁻¹' (U : Set B)))
      (WeilBeta.archMeasure μ U) := ⟨measurable_fst,rfl⟩
  have hr (d : ℕ) := finite_slice (HigherWeilOrdinary.archMeasure K d)
    (HigherWeilOrdinary.finiteHaar K d) HigherWeilOrdinary.finiteHaar_self
  apply arch_product hp hq (hr m) (hr n)
    (measurable_snd (PfaffianWeilAdeles.ordinaryU_open K m).measurableSet)
    (measurable_snd (PfaffianWeilAdeles.ordinaryU_open K n).measurableSet) f _ hf
  · exact Set.ext hd
  · unfold archCoordinates
    have := hf.measurable
    fun_prop
  · exact funext he


theorem integral_iff {I : Type} {l r u q t : I → Prop}
    (h : ∀ i, (l i ∧ r i) ↔ u i ∧ q i ∧ t i) :
    ((∀ i, l i) ∧ (∀ i, r i)) ↔ (∀ i, u i) ∧ (∀ i, q i) ∧ (∀ i, t i) :=
  ⟨fun a => ⟨fun i => ((h i).mp ⟨a.1 i,a.2 i⟩).1,fun i => ((h i).mp ⟨a.1 i,a.2 i⟩).2.1,
    fun i => ((h i).mp ⟨a.1 i,a.2 i⟩).2.2⟩,
    fun a => ⟨fun i => ((h i).mpr ⟨a.1 i,a.2.1 i,a.2.2 i⟩).1,
      fun i => ((h i).mpr ⟨a.1 i,a.2.1 i,a.2.2 i⟩).2⟩⟩

end SelmerRank.HigherSiegel
