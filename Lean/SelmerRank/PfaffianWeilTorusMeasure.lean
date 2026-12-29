import SelmerRank.PfaffianWeilTorusDomain
import SelmerRank.WeilRestrictedTopology

/-! Invariance of the idèle measure and measurability of its operations. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option Elab.async false
noncomputable section
open NumberField Filter Set MeasureTheory TopologicalSpace
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank.PfaffianWeilTorus
open PfaffianWeilAdeles
open CubicWeilArch (archCentral)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

theorem units_second_countable (M : Type) [Monoid M] [TopologicalSpace M] [SecondCountableTopology M] :
    SecondCountableTopology Mˣ := by
  let : SecondCountableTopology Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

instance torusF_second_countable : SecondCountableTopology (TorusF K) := by
  let := finitePrime_countable (K:=K)
  let (v : FinitePrime K) : SecondCountableTopology (LocalField v)ˣ := units_second_countable _
  exact WeilRestricted.second_countable PfaffianWeilLocal.unit PfaffianWeilLocal.unit_open

omit [NumberField K] in
theorem measurable_arch_iff {X : Type} [MeasurableSpace X] (f : X → Arch K) :
    Measurable f ↔ Measurable (val ∘ f) := by
  refine ⟨fun h => val_measurable.comp h,fun h => Measurable.of_eval fun v => ?_⟩
  apply measurable_comap_iff.mpr
  exact (measurable_pi_apply v).comp h

instance arch_mul : MeasurableMul₂ (Arch K) := by
  refine ⟨(measurable_arch_iff _).mpr ?_⟩
  exact (val_measurable.comp measurable_fst).mul (val_measurable.comp measurable_snd)

instance arch_inv : MeasurableInv (Arch K) := by
  refine ⟨(measurable_arch_iff _).mpr ?_⟩
  have h : val ∘ (Inv.inv : Arch K → Arch K) = fun z => (val z)⁻¹ := by
    funext z v
    exact Units.val_inv_eq_inv_val _
  rw [h]
  exact val_measurable.inv

instance torus_mul : MeasurableMul₂ (Torus K) :=
  ⟨(measurable_fst.fst.mul measurable_snd.fst).prodMk
    (measurable_fst.snd.mul measurable_snd.snd)⟩

instance torus_inv : MeasurableInv (Torus K) :=
  ⟨measurable_fst.inv.prodMk measurable_snd.inv⟩

omit [NumberField K] in
theorem lift_val (z : Arch K) : lift (val z) = z := by
  funext v
  exact Units.ext (congrFun (val_lift (val_regular z)) v)

theorem arch_mul_preserving (t : Arch K) :
    MeasurePreserving (fun z => t*z) (archMeasure K) (archMeasure K) := by
  have h := (CubicWeilUnit.archCentral_mul (val_regular t)).comp val_preserving
  have he : (fun z => t*z) = lift ∘ ((fun z => val t * z) ∘ val) := by
    funext z
    exact (lift_val (t*z)).symm
  rw [he]
  exact (show MeasurePreserving lift (archCentral K) (archMeasure K) from
    ⟨lift_measurable,rfl⟩).comp h

theorem measure_right (t : Torus K) :
    MeasurePreserving (fun z => z*t) (measure K) (measure K) := by
  have h := (arch_mul_preserving t.1).prod (measurePreserving_mul_left (finiteHaar K) t.2)
  have he : (fun z : Torus K => z*t) = (fun z => t*z) := funext fun z => mul_comm z t
  rw [he]
  exact h

def cut (K : Type) [Field K] [NumberField K] :=
  HigherWeilPair.strip (domain K) logTorus 1 0

theorem cut_measurable : MeasurableSet (cut K) :=
  HigherWeilPair.strip_measurable domain_measurable logTorus_measurable 1 0

theorem cut_mass : measure K (cut K) = CubicWeilUnfold.classMass K := by
  rw [cut,strip_mass 1 (by decide),Nat.cast_one,div_one]

end SelmerRank.PfaffianWeilTorus
