import SelmerRank.QuarticArchChartTransport

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace
open SelmerRank.QuarticPGLChart SelmerRank.QuarticPoint
open scoped Classical ENNReal MatrixGroups Topology NumberField BigOperators

namespace SelmerRank.QuarticArchChart
/- Pass the explicit graph and its projection to the completion at a single infinite place. -/
section


attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel

variable {K : Type} [Field K] (v : InfinitePlace K)

local instance completionProper : ProperSpace v.Completion :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _

def placeBase (σ : Bool) : Set (Fin 2→v.Completion) :=
  {p | nonsingular p ∧ archCurveLabel v (shortCurve p)=σ}

def placeGraph (t : ℝ) (b : Bool) (p : Fin 2→v.Completion) (f : BinaryQuartic v.Completion) :=
  archCurveGraph v (shortCurve p) t b f

def placeWindow (σ b : Bool) (t : ℝ) (H : Matrix (Fin 2) (Fin 2) v.Completion) :=
  graphRegion (placeBase v σ) (placeGraph v t b) H

def realBase (σ : Bool) : Set (Fin 2→ℝ) :=
  {p | nonsingular p ∧ decide (threeReal (p 0) (p 1))=σ}

def complexBase (σ : Bool) : Set (Fin 2→ℂ) :=
  {p | nonsingular p ∧ true=σ}

theorem nonsingular_measurable {F : Type} [NontriviallyNormedField F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] : MeasurableSet {p : Fin 2→F | nonsingular p} :=
  (isOpen_ne_fun (by fun_prop : Continuous (fun p : Fin 2→F=>4*(p 0)^3+27*(p 1)^2))
    continuous_const).measurableSet

theorem realBase_measurable (σ : Bool) : MeasurableSet (realBase σ) := by
  change MeasurableSet ({p : Fin 2→ℝ | nonsingular p} ∩
    {p : Fin 2→ℝ | decide (threeReal (p 0) (p 1))=σ})
  apply MeasurableSet.inter nonsingular_measurable
  cases σ
  · simpa [threeRoots,Set.compl_ofPred] using threeRoots_open.measurableSet.compl
  · simpa [threeRoots] using threeRoots_open.measurableSet

theorem complexBase_measurable (σ : Bool) : MeasurableSet (complexBase σ) := by
  cases σ
  · simp [complexBase]
  · simpa [complexBase] using (nonsingular_measurable (F:=ℂ))

theorem coords_nonsingular {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    (e : F ≃+* E) (x : Fin 2→F) : nonsingular (coords e 2 x) ↔ nonsingular x := by
  have he : 4*(coords e 2 x 0)^3+27*(coords e 2 x 1)^2=e (4*(x 0)^3+27*(x 1)^2) := by
    simp [coords,map_ofNat]
  rw [nonsingular,nonsingular,he,map_ne_zero_iff _ e.injective]

theorem base_real (hv : v.IsReal) (σ : Bool) :
    placeBase v σ=coords (Completion.ringEquivRealOfIsReal hv) 2 ⁻¹' realBase σ := by
  ext p
  rw [placeBase,Set.mem_ofPred,Set.mem_preimage,realBase,Set.mem_ofPred,coords_nonsingular]
  simp only [archCurveLabel,archSignLabel,ite_eq_left hv,←Completion.extensionEmbeddingOfIsReal_apply hv,
    Complex.ofReal_re]
  rfl

theorem base_complex (hv : v.IsComplex) (σ : Bool) :
    placeBase v σ=coords (Completion.ringEquivComplexOfIsComplex hv) 2 ⁻¹' complexBase σ := by
  ext p
  rw [placeBase,Set.mem_ofPred,Set.mem_preimage,complexBase,Set.mem_ofPred,coords_nonsingular]
  simp only [archCurveLabel,archSignLabel,ite_eq_right (not_isReal_iff_isComplex.mpr hv)]

theorem placeBase_measurable (σ : Bool) : MeasurableSet (placeBase v σ) := by
  rcases v.isReal_or_isComplex with hr|hc
  · rw [base_real v hr]
    exact (realBase_measurable σ).preimage (coords_continuous _
      (Completion.isometryEquivRealOfIsReal hr).isometry_toFun 2).measurable
  · rw [base_complex v hc]
    exact (complexBase_measurable σ).preimage (coords_continuous _
      (Completion.isometryEquivComplexOfIsComplex hc).isometry_toFun 2).measurable

theorem place_map (μ : Measure v.Completion) [μ.IsAddHaarMeasure]
    (σ b : Bool) (hb : archLabelAllowed v σ b) (t : ℝ) (ht : 0<t)
    (H : Matrix (Fin 2) (Fin 2) v.Completion) (hH : H.det≠0) :
    MeasurableSet (placeWindow v σ b t H) ∧
      Measure.map pair ((vector μ 5).restrict (placeWindow v σ b t H))=
        factor μ v.mult • (vector μ 2).restrict (placeBase v σ) := by
  unfold placeWindow
  rcases v.isReal_or_isComplex with hr|hc
  · let e := Completion.ringEquivRealOfIsReal hr
    have he : Isometry e := (Completion.isometryEquivRealOfIsReal hr).isometry_toFun
    let : (μ.map e).IsAddHaarMeasure := coords_haar e he μ
    rw [base_real v hr,hr.mult_eq_one]
    rw [archLabelAllowed,ite_eq_left hr] at hb
    have ha (p : Fin 2→ℝ) (hp : p∈realBase σ) : archRealAllowed (p 0) (p 1) b :=
      fun h=>of_decide_eq_true (hp.2.trans (hb h))
    have hm : (H.map e.toRingHom).det≠0 := by
      exact (e.toRingHom.map_det H).symm.trans_ne ((map_ne_zero_iff _ e.injective).mpr hH)
    refine graph_pushforward e he μ 1 _ (realBranch t b) _ _ (realBase_measurable σ) ?_
      (real_map _ t ht _ hm b (realBase_measurable σ) (fun _ hp=>hp.1) ha)
    intro p hp f
    rw [placeGraph,archCurveGraph_real v _ hr,archRealGraph]
    exact ⟨fun h=>h.2.2.2,fun h=>⟨ht,hp.1,ha _ hp,h⟩⟩
  · let e := Completion.ringEquivComplexOfIsComplex hc
    have he : Isometry e := (Completion.isometryEquivComplexOfIsComplex hc).isometry_toFun
    let : (μ.map e).IsAddHaarMeasure := coords_haar e he μ
    have hnr := not_isReal_iff_isComplex.mpr hc
    rw [base_complex v hc,hc.mult_eq_two]
    rw [archLabelAllowed,ite_eq_right hnr] at hb
    have hm : (H.map e.toRingHom).det≠0 := by
      exact (e.toRingHom.map_det H).symm.trans_ne ((map_ne_zero_iff _ e.injective).mpr hH)
    refine graph_pushforward e he μ 2 _ (fun p=>archComplexSection (p 0) (p 1) t) _ _
      (complexBase_measurable σ) ?_ (complex_map _ t ht _ hm (complexBase_measurable σ) (fun _ hp=>hp.1))
    intro p hp f
    rw [placeGraph,archCurveGraph_complex v _ hnr,archComplexGraph]
    exact ⟨fun h=>h.2.2.2,fun h=>⟨hb,ht,hp.1,h⟩⟩

end

end SelmerRank.QuarticArchChart
