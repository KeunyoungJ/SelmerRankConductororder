import SelmerRank.LocalVectorResidueMass
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Analysis.Normed.Field.ProperSpace

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set NumberField
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

instance quarticLocalField_charZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

instance quarticLocalField_nontriviallyNormed : NontriviallyNormedField (LocalField v) :=
  Valued.toNontriviallyNormedField (LocalField v) (WithZero (Multiplicative ℤ))

theorem localRing_isOpen : IsOpen (LocalIntegers v : Set (LocalField v)) :=
  Valued.isOpen_valuationSubring (LocalField v)

instance quarticLocalField_locallyCompact : LocallyCompactSpace (LocalField v) :=
  (localRing_isCompact v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((localRing_isOpen v).mem_nhds (show (0:LocalField v)∈LocalIntegers v from zero_mem _))

instance quarticLocalField_proper : ProperSpace (LocalField v) :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _

instance quarticLocalField_measurableSpace : MeasurableSpace (LocalField v) := borel _

instance quarticLocalField_borelSpace : BorelSpace (LocalField v) := ⟨rfl⟩

def localRingPositiveCompacts : TopologicalSpace.PositiveCompacts (LocalField v) :=
  ⟨⟨LocalIntegers v,localRing_isCompact v⟩,
    by rw [(localRing_isOpen v).interior_eq]; exact ⟨0,zero_mem _⟩⟩

/-- Additive Haar measure on the entire completion, normalized on its
valuation ring. -/
def localFieldHaar : Measure (LocalField v) :=
  Measure.addHaarMeasure (localRingPositiveCompacts v)

instance localFieldHaar_isAddHaarMeasure : (localFieldHaar v).IsAddHaarMeasure := by
  unfold localFieldHaar
  infer_instance

theorem localFieldHaar_ring_mass : localFieldHaar v (LocalIntegers v : Set (LocalField v))=1 :=
  Measure.addHaarMeasure_self

theorem localFieldHaar_comap :
    (localFieldHaar v).comap (fun x : LocalIntegers v=>(x:LocalField v))=localHaar v := by
  let f := (LocalIntegers v).subtype.toAddMonoidHom
  have hf : Topology.IsOpenEmbedding f := (localRing_isOpen v).isOpenEmbedding_subtypeVal
  let μ := (localFieldHaar v).comap f
  let : μ.IsAddHaarMeasure := Measure.IsAddHaarMeasure.comap (mH:=ContinuousAdd.measurableAdd) _ hf
  have hμ : μ Set.univ=1 := by
    change (localFieldHaar v).comap f Set.univ=1
    rw [hf.measurableEmbedding.comap_apply,Set.image_univ]
    have he : Set.range f=(LocalIntegers v : Set (LocalField v)) := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x,hx⟩,rfl⟩
    rw [he]
    exact localFieldHaar_ring_mass v
  let : IsProbabilityMeasure μ := ⟨hμ⟩
  exact (Measure.addHaarMeasure_eq_iff ⊤ μ).mpr hμ |>.symm

theorem localFieldHaar_map :
    Measure.map (fun x : LocalIntegers v=>(x:LocalField v)) (localHaar v)=
      (localFieldHaar v).restrict (LocalIntegers v : Set (LocalField v)) := by
  rw [←localFieldHaar_comap v]
  have hf : Topology.IsOpenEmbedding (fun x : LocalIntegers v=>(x:LocalField v)) :=
    (localRing_isOpen v).isOpenEmbedding_subtypeVal
  rw [hf.measurableEmbedding.map_comap]
  congr 1
  exact Subtype.range_coe_subtype

def localFieldVectorHaar (n : ℕ) : Measure (Fin n→LocalField v) :=
  Measure.pi fun _ : Fin n=>localFieldHaar v

instance localFieldVectorHaar_isAddHaarMeasure (n : ℕ) :
    (localFieldVectorHaar v n).IsAddHaarMeasure := by
  unfold localFieldVectorHaar
  infer_instance

theorem localFieldVectorHaar_map (n : ℕ) :
    Measure.map (fun x : Fin n→LocalIntegers v=>fun i=>(x i:LocalField v)) (localVectorHaar v n)=
      (localFieldVectorHaar v n).restrict (Set.pi Set.univ fun _=> (LocalIntegers v : Set (LocalField v))) := by
  have h := Measure.pi_map_pi (μ:=fun _ : Fin n=>localHaar v)
    (f:=fun _ : Fin n=>fun x : LocalIntegers v=>(x:LocalField v))
    (fun _=>continuous_subtype_val.measurable.aemeasurable)
  rw [localVectorHaar,h,localFieldVectorHaar]
  simp_rw [localFieldHaar_map]
  rw [Measure.restrict_pi_pi]

end SelmerRank
