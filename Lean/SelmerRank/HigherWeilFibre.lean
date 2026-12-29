import SelmerRank.HigherWeilVector
import SelmerRank.HigherWeilCoordinates
import Mathlib.MeasureTheory.Integral.Marginal

/-! The first column and two residual coordinates are independent under
the section change of variables. The determinant density belongs to the
lower block alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.HigherWeilUnfold
open CubicWeilUnfold (Arch modulus pi_with_density)
open HigherWeilArch (archSourceMeasure)
variable {n : ℕ} {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

def lowerMeasure (n : ℕ) (K : Type) [Field K] [NumberField K] :=
  (archGauge K n).withDensity (fun G => ENNReal.ofReal (modulus G)⁻¹)

theorem lowerMeasure_eq :
    lowerMeasure n K = Measure.pi (fun v : InfinitePlace K =>
      (CubicWeilArch.gauge n v.mult (mixedPlaceVolume v)).withDensity (HigherWeilArch.residual (n:=n) v.mult)) := by
  let (v : InfinitePlace K) : SigmaFinite (CubicWeilArch.gauge n v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  rw [pi_with_density _ _ (fun v => HigherWeilArch.residual_measurable (n:=n) _) (fun _ _ => ENNReal.ofReal_ne_top)]
  unfold lowerMeasure archGauge
  congr 1
  funext G
  rw [modulus,← Finset.prod_inv_distrib,ENNReal.ofReal_prod_of_nonneg]
  · simp only [HigherWeilArch.residual,inv_pow]
  · exact fun _ _ => by positivity

abbrev Column (n : ℕ) (K : Type) [Field K] := ArchVector K (n+1)
abbrev Row (n : ℕ) (K : Type) [Field K] := ArchVector K n

def pack (p : Column n K × (Row n K × Arch n K)) : Fibre n K :=
  fun v => (p.1 v, p.2.1 v, p.2.2 v)

theorem pack_preserving :
    MeasurePreserving (pack (n:=n) (K:=K))
      ((archVectorHaar mixedPlaceVolume (n+1)).prod
        ((archVectorHaar mixedPlaceVolume n).prod (lowerMeasure n K))) (archSourceMeasure n K) := by
  let μ := fun v : InfinitePlace K => vecMeasure (n+1) (mixedPlaceVolume v)
  let ν := fun v : InfinitePlace K => vecMeasure n (mixedPlaceVolume v)
  let ρ := fun v : InfinitePlace K => (CubicWeilArch.gauge n v.mult (mixedPlaceVolume v)).withDensity (HigherWeilArch.residual (n:=n) v.mult)
  let (v : InfinitePlace K) : SigmaFinite (CubicWeilArch.gauge n v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let (v : InfinitePlace K) : SigmaFinite (ρ v) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  rw [lowerMeasure_eq]
  have h := (zip_preserving μ (fun v => (ν v).prod (ρ v))).comp
    ((MeasurePreserving.id (Measure.pi μ)).prod (zip_preserving ν ρ))
  exact h

def coordinates (x : Column n K) : Coordinates (n+1) K :=
  HigherWeilLattice.coords (n+1) K ((HigherWeilLattice.tupleEquiv (n+1) K).symm x)

theorem column_preserving :
    MeasurePreserving (coordinates (n:=n) (K:=K)) (archVectorHaar mixedPlaceVolume (n+1)) volume := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (HigherWeilLattice.Space (n+1) K) := Pi.borelSpace
  let e := HigherWeilLattice.tupleEquiv (n+1) K
  have he : MeasurePreserving e volume (archVectorHaar mixedPlaceVolume (n+1)) :=
    ⟨mixedVector_measurable (n+1),HigherWeilLattice.tupleEquiv_map⟩
  have hm : Measurable e.symm := by
    apply Measurable.of_eval
    intro i
    simp only [e,HigherWeilLattice.tupleEquiv,Equiv.coe_fn_symm_mk,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    apply Measurable.prodMk
    · exact Measurable.of_eval fun v => (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val))
    · exact Measurable.of_eval fun v => (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val))
  exact HigherWeilLattice.coords_measurePreserving.comp
    (MeasurePreserving.symm (show MeasurableEquiv _ _ from ⟨e,he.measurable,hm⟩) he)

def unpackRow (u : Row n K) : Fin n → mixedSpace K :=
  fun i => InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => u v i)

theorem row_preserving :
    MeasurePreserving (unpackRow (n:=n) (K:=K)) (archVectorHaar mixedPlaceVolume n) volume := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Fin n → mixedSpace K) := Pi.borelSpace
  have hm : Measurable (unpackRow (n:=n) (K:=K)) := by
    apply Measurable.of_eval
    intro i
    simp only [unpackRow,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    apply Measurable.prodMk
    · exact Measurable.of_eval fun v => (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val))
    · exact Measurable.of_eval fun v => (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val))
  refine ⟨hm,?_⟩
  rw [← mixedVector_map,Measure.map_map hm (mixedVector_measurable _)]
  have he : unpackRow ∘ mixedVector (K:=K) n = id := by
    funext x i
    change InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => mixedTuple (x i) v) = x i
    simp_rw [← CubicWeilLattice.tupleEquiv_mul]
    exact (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply _
  rw [he,Measure.map_id]

end SelmerRank.HigherWeilUnfold
