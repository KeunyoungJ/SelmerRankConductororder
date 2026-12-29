import SelmerRank.PfaffianWeilTopology
import SelmerRank.HigherWeilTranslate

/-! Measurable coordinates shared by the level-four and level-five
restricted products. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
noncomputable section
open Matrix NumberField Filter Set MeasureTheory TopologicalSpace
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.HigherWeilMeasurable
open PfaffianWeilLocal PfaffianWeilTopology PfaffianWeilAdeles

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel QuarticArchChart.completionProper

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

section Local
variable {F : Type} [Field F] [TopologicalSpace F]

local instance unit_borel [ContinuousInv₀ F] [MeasurableSpace F] [BorelSpace F] : BorelSpace Fˣ := by
  constructor
  change MeasurableSpace.comap (Units.val : Fˣ → F) inferInstance = borel _
  rw [BorelSpace.measurable_eq (α:=F),← borel_comap,← (Units.isEmbedding_val₀ (G₀:=F)).isInducing.eq_induced]

local instance gl_measurable : MeasurableSpace (GL (Fin m) F) := borel _
local instance gl_borel : BorelSpace (GL (Fin m) F) := ⟨rfl⟩

variable [IsTopologicalRing F]

theorem continuous_scalar :
    Continuous (GeneralLinearGroup.scalar (Fin m) (R:=F)) := by
  have h : Continuous (fun t : Fˣ => (GeneralLinearGroup.scalar (Fin m) t).val) :=
    (continuous_pi fun _ => Units.continuous_val).matrix_diagonal
  refine Units.continuous_iff.mpr ⟨h,?_⟩
  simp_rw [← map_inv]
  exact h.comp continuous_inv

end Local

attribute [local instance] unit_borel gl_measurable gl_borel

theorem torus_standard : StandardBorelSpace (Torus K) := by
  let (v : InfinitePlace K) : SecondCountableTopology v.Completionˣ :=
    PfaffianWeilTorus.units_second_countable _
  apply standard_group

theorem ordinary_countable_data (m : ℕ) : MeasurableSpace.CountablyGenerated (Ordinary K m) ∧
    MeasurableSingletonClass (Ordinary K m) := by
  let := finitePrime_countable (K:=K)
  let : SecondCountableTopology (OrdinaryF K m) :=
    WeilRestricted.second_countable (fun v => ordinary v m) (fun v => ordinary_open v m)
  let : MeasurableSpace.CountablyGenerated (HigherWeilOrdinary.Infinite K m) :=
    MeasurableSpace.CountablyGenerated.comap HigherWeilOrdinary.rows
  let : MeasurableSingletonClass (HigherWeilOrdinary.Infinite K m) := by
    constructor
    intro x
    have he : {x} = HigherWeilOrdinary.rows ⁻¹' {HigherWeilOrdinary.rows x} := by
      ext y
      exact ⟨fun h => congrArg _ (show y = x from h),fun h => funext fun v =>
        Units.ext (Matrix.ext fun i j => congrFun (congrFun (congrFun h v) i) j)⟩
    rw [he]
    exact HigherWeilOrdinary.rows_measurable (measurableSet_singleton _)
  exact ⟨inferInstance,inferInstance⟩

theorem ordinary_countablySeparated : MeasurableSpace.CountablySeparated (Ordinary K m) := by
  obtain ⟨_,_⟩ := ordinary_countable_data (K:=K) m
  infer_instance

theorem ordinary_pair_countablySeparated (m n : ℕ) :
    MeasurableSpace.CountablySeparated (Ordinary K m × Ordinary K n) := by
  obtain ⟨_,_⟩ := ordinary_countable_data (K:=K) m
  obtain ⟨_,_⟩ := ordinary_countable_data (K:=K) n
  infer_instance

theorem ordinary_measurable {X : Type} [MeasurableSpace X] {f : X → Ordinary K m}
    (ha : ∀ v, Measurable (fun x => (f x).1 v)) (hf : ∀ v, Measurable (fun x => (f x).2 v)) :
    Measurable f := by
  let := finitePrime_countable (K:=K)
  refine Measurable.prodMk (HigherWeilOrdinary.measurable_rows_iff.mp ?_)
    (WeilRestricted.measurable_of_eval (fun v => ordinary v m) (fun v => ordinary_open v m) hf)
  refine Measurable.of_eval fun v => Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have hv : Continuous (fun g : GL (Fin m) v.Completion => g.val) := Units.continuous_val
  have h : Continuous (fun g : GL (Fin m) v.Completion => g.val i j) := hv.matrix_elem i j
  exact h.measurable.comp (ha v)

end SelmerRank.HigherWeilMeasurable
