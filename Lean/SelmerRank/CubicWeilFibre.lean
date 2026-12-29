import SelmerRank.CubicWeilVector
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

namespace SelmerRank.CubicWeilUnfold
section
variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    [∀ i, Nonempty (X i)] (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))

include hf in
theorem integral_product : (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) =
    ∏ i, ∫⁻ x, f i x ∂μ i := by
  let F := fun x : ∀ i, X i => ∏ i, f i (x i)
  have hm : Measurable F := Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have he (s : Finset ι) (x : ∀ i, X i) :
      lmarginal μ s F x = (∏ i ∈ s, ∫⁻ y, f i y ∂μ i) * ∏ i ∈ sᶜ, f i (x i) := by
    induction s using Finset.induction generalizing x with
    | empty => simp [F]
    | insert i s hi ih =>
      rw [lmarginal_insert F hm hi,Finset.prod_insert hi]
      simp_rw [ih,Finset.compl_insert, ← Finset.mul_prod_erase _ _ (Finset.mem_compl.mpr hi),
        Function.update_self]
      have h (y : X i) : ∏ j ∈ sᶜ.erase i, f j (Function.update x i y j) =
          ∏ j ∈ sᶜ.erase i, f j (x j) :=
        Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp_rw [h,← mul_assoc, mul_comm (∏ j ∈ s, ∫⁻ z, f j z ∂μ j)]
      simp_rw [mul_assoc]
      rw [lintegral_mul_const _ (hf i)]
  let x : ∀ i, X i := fun i => Classical.arbitrary (X i)
  rw [lintegral_eq_lmarginal_univ x,he]
  simp

include hf in
theorem pi_with_density (h : ∀ i x, f i x ≠ ⊤) :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  let (i : ι) : SigmaFinite ((μ i).withDensity (f i)) :=
    SigmaFinite.withDensity_of_ne_top' (h i)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have he : (univ.pi s).indicator (fun x => ∏ i, f i (x i)) =
      fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ _)) _).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, x i ∈ s i from by simpa [Set.mem_pi] using hx)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [he,integral_product μ _ (fun i => (hf i).indicator (hs i))]
  simp_rw [lintegral_indicator (hs _),withDensity_apply _ (hs _)]

end

variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

def lowerMeasure (K : Type) [Field K] [NumberField K] :=
  (archGauge K 2).withDensity (fun G => ENNReal.ofReal (modulus G)⁻¹)

theorem lowerMeasure_eq :
    lowerMeasure K = Measure.pi (fun v : InfinitePlace K =>
      (gauge 2 v.mult (mixedPlaceVolume v)).withDensity (residual v.mult)) := by
  let (v : InfinitePlace K) : SigmaFinite (gauge 2 v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  rw [pi_with_density _ _ (fun v => residual_measurable _) (fun _ _ => ENNReal.ofReal_ne_top)]
  unfold lowerMeasure archGauge
  congr 1
  funext G
  rw [modulus,← Finset.prod_inv_distrib,ENNReal.ofReal_prod_of_nonneg]
  · simp only [CubicWeilArch.residual,inv_pow]
  · exact fun _ _ => by positivity

abbrev Column (K : Type) [Field K] := ArchVector K 3
abbrev Row (K : Type) [Field K] := ArchVector K 2

def pack (p : Column K × (Row K × Arch 2 K)) : Fibre K :=
  fun v => (p.1 v, p.2.1 v, p.2.2 v)

theorem pack_preserving :
    MeasurePreserving (pack (K:=K))
      ((archVectorHaar mixedPlaceVolume 3).prod
        ((archVectorHaar mixedPlaceVolume 2).prod (lowerMeasure K))) (archSourceMeasure K) := by
  let μ := fun v : InfinitePlace K => vecMeasure 3 (mixedPlaceVolume v)
  let ν := fun v : InfinitePlace K => vecMeasure 2 (mixedPlaceVolume v)
  let ρ := fun v : InfinitePlace K => (gauge 2 v.mult (mixedPlaceVolume v)).withDensity (residual v.mult)
  let (v : InfinitePlace K) : SigmaFinite (gauge 2 v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let (v : InfinitePlace K) : SigmaFinite (ρ v) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  rw [lowerMeasure_eq]
  have h := (zip_preserving μ (fun v => (ν v).prod (ρ v))).comp
    ((MeasurePreserving.id (Measure.pi μ)).prod (zip_preserving ν ρ))
  exact h

def coordinates (x : Column K) : Coordinates K :=
  CubicWeilLattice.coords K ((CubicWeilLattice.tupleEquiv K).symm x)

theorem column_preserving :
    MeasurePreserving (coordinates (K:=K)) (archVectorHaar mixedPlaceVolume 3) volume := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (CubicWeilLattice.Space K) := Pi.borelSpace
  let e := CubicWeilLattice.tupleEquiv K
  have he : MeasurePreserving e volume (archVectorHaar mixedPlaceVolume 3) :=
    ⟨mixedVector_measurable 3,CubicWeilLattice.tupleEquiv_map⟩
  have hm : Measurable e.symm := by
    apply Measurable.of_eval
    intro i
    simp only [e,CubicWeilLattice.tupleEquiv,Equiv.coe_fn_symm_mk,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    apply Measurable.prodMk
    · exact Measurable.of_eval fun v => (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val))
    · exact Measurable.of_eval fun v => (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val))
  exact CubicWeilLattice.coords_measurePreserving.comp
    (MeasurePreserving.symm (show MeasurableEquiv _ _ from ⟨e,he.measurable,hm⟩) he)

def unpackRow (u : Row K) : Fin 2 → mixedSpace K :=
  fun i => InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => u v i)

theorem row_preserving :
    MeasurePreserving (unpackRow (K:=K)) (archVectorHaar mixedPlaceVolume 2) volume := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Fin 2 → mixedSpace K) := Pi.borelSpace
  have hm : Measurable (unpackRow (K:=K)) := by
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
  have he : unpackRow ∘ mixedVector (K:=K) 2 = id := by
    funext x i
    change InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => mixedTuple (x i) v) = x i
    simp_rw [← CubicWeilLattice.tupleEquiv_mul]
    exact (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply _
  rw [he,Measure.map_id]

end SelmerRank.CubicWeilUnfold
