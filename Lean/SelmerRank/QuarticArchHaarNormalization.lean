import SelmerRank.QuarticPGLChartHaarCut

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace
open scoped Classical ENNReal MatrixGroups Topology NumberField

namespace SelmerRank.QuarticPGLChart

section
variable {K : Type} [Field K] [NumberField K]

local instance completionNormed (v : InfinitePlace K) : NontriviallyNormedField v.Completion where
  toNormedField := inferInstance
  non_trivial := ⟨2,by rw [quarticArchWindow_norm_two]; norm_num⟩

local instance completionSecondCountable (v : InfinitePlace K) : SecondCountableTopology v.Completion :=
  (Completion.isometry_extensionEmbedding v).isEmbedding.secondCountableTopology

local instance completionMeasurable (v : InfinitePlace K) : MeasurableSpace v.Completion := borel _
local instance completionBorel (v : InfinitePlace K) : BorelSpace v.Completion := ⟨rfl⟩
local instance placeMeasurable (v : InfinitePlace K) : MeasurableSpace (PGL(Fin 2,v.Completion))ᵐᵒᵖ :=
  borel _
local instance placeBorel (v : InfinitePlace K) : BorelSpace (PGL(Fin 2,v.Completion))ᵐᵒᵖ :=
  ⟨rfl⟩

omit [NumberField K] in
theorem completion_invariant (v : InfinitePlace K)
    (μ : Measure v.Completion) [μ.IsAddHaarMeasure] (g : GL (Fin 2) v.Completion) :
    Measure.map (right g.val) (weight μ v.mult)=weight μ v.mult := by
  rcases v.isReal_or_isComplex with hr|hc
  · rw [hr.mult_eq_one]
    exact right_map_density_transfer (Completion.ringEquivRealOfIsReal hr)
      (Completion.isometryEquivRealOfIsReal hr).isometry_toFun 1 μ
      (fun ν _ g=>right_map_density g 1 real_det ν) g
  · rw [hc.mult_eq_two]
    exact right_map_density_transfer (Completion.ringEquivComplexOfIsComplex hc)
      (Completion.isometryEquivComplexOfIsComplex hc).isometry_toFun 2 μ
      (fun ν _ g=>right_map_density g 2 complex_det ν) g

omit [NumberField K] in
theorem completion_scale (v : InfinitePlace K)
    (μ : Measure v.Completion) [μ.IsAddHaarMeasure]
    (ν : Measure (PGL(Fin 2,v.Completion))ᵐᵒᵖ) [ν.IsHaarMeasure] :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧ groupMeasure μ v.mult=C • ν :=
  groupMeasure_scale μ v.mult_pos (completion_invariant v μ) ν

abbrev ArchSource (K : Type) [Field K] := ∀ v : InfinitePlace K, Fin 3→v.Completion

def archChart (x : ArchSource K) : QuarticArchGroup K := fun v=>chart (x v)

def archRegular (K : Type) [Field K] : Set (ArchSource K) :=
  {x | ∀ v,x v∈regular v.Completion}

def archWeight (μ : ∀ v : InfinitePlace K,Measure v.Completion) : Measure (ArchSource K) :=
  Measure.pi (fun v=>weight (μ v) v.mult)

theorem measurable_pi_borel {ι : Type} [Countable ι] {Y : ι→Type}
    [∀ i,TopologicalSpace (Y i)] [∀ i,SecondCountableTopology (Y i)]
    [∀ i,MeasurableSpace (Y i)] [∀ i,BorelSpace (Y i)] {X : Type} [MeasurableSpace X]
    {f : X→∀ i,Y i} (h : ∀ i,Measurable (fun x=>f x i)) :
    @Measurable X (∀ i,Y i) _ (borel _) f := by
  have h' : Measurable f := Measurable.of_eval h
  rwa [←BorelSpace.measurable_eq]

theorem archChart_measurable : Measurable (archChart (K:=K)) := by
  let (v : InfinitePlace K) : SecondCountableTopology (PGL(Fin 2,v.Completion))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact measurable_pi_borel (Y:=fun v : InfinitePlace K=>(PGL(Fin 2,v.Completion))ᵐᵒᵖ) (f:=archChart) (fun v=>(chart_measurable (F:=v.Completion)).comp
    (measurable_pi_apply (X:=fun v : InfinitePlace K=>Fin 3→v.Completion) v))

theorem archRegular_measurable : MeasurableSet (archRegular K) := by
  rw [archRegular,Set.ofPred_forall]
  exact MeasurableSet.iInter fun v=>regular_open.measurableSet.preimage (measurable_pi_apply v)

theorem archChart_continuousOn : ContinuousOn (archChart (K:=K)) (archRegular K) := by
  apply continuousOn_pi.mpr
  intro v
  exact chart_continuousOn.comp (continuous_apply v).continuousOn (fun _ hx=>hx v)

theorem archChart_injOn : InjOn (archChart (K:=K)) (archRegular K) := by
  intro x hx y hy he
  exact funext fun v=>chart_injOn (hx v) (hy v) (congrFun he v)

variable (μ : ∀ v : InfinitePlace K,Measure v.Completion) [∀ v,(μ v).IsAddHaarMeasure]

theorem archRegular_ae : ∀ᵐ x ∂archWeight μ,x∈archRegular K := by
  let (v : InfinitePlace K) : SigmaFinite (weight (μ v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  exact ae_all_iff.mpr (fun v=>
    (Measure.tendsto_eval_ae_ae (μ:=fun v=>weight (μ v) v.mult) (i:=v)).eventually
      (regular_ae (μ v) v.mult_pos))

theorem archChart_invariant :
    (Measure.map (archChart (K:=K)) (archWeight μ)).IsMulLeftInvariant := by
  constructor
  intro z
  choose g hg using fun v=>ProjGenLinGroup.mk_surjective (z v).unop
  let T := fun (x : ArchSource K) v=>right (g v).val (x v)
  have hT : Measurable T :=
    Measurable.of_eval (fun v=>(right_measurable _).comp (measurable_pi_apply v))
  let ρ := fun v=>weight (μ v) v.mult
  let (v : InfinitePlace K) : SigmaFinite (ρ v) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  let (v : InfinitePlace K) : SigmaFinite ((ρ v).map (right (g v).val)) := by
    rw [show (ρ v).map (right (g v).val)=ρ v from completion_invariant v (μ v) (g v)]
    infer_instance
  have hν : (archWeight μ).map T=archWeight μ := by
    have h := Measure.pi_map_pi (μ:=ρ) (f:=fun v=>right (g v).val)
      (fun v=>(right_measurable _).aemeasurable)
    exact h.trans (congrArg Measure.pi (funext fun v=>completion_invariant v (μ v) (g v)))
  have hp : ∀ᵐ x ∂archWeight μ,∀ v,x v∈domain (g v).val := by
    apply ae_all_iff.mpr
    intro v
    apply (Measure.tendsto_eval_ae_ae (μ:=ρ) (i:=v)).eventually
    exact (ae_withDensity_iff (density_measurable v.mult)).mpr <|
      (domain_ae _ (g v).det_ne_zero (μ v)).mono (fun _ hx _=>hx)
  have he : (fun y=>z*y) ∘ archChart =ᵐ[archWeight μ] archChart ∘ T := by
    filter_upwards [archRegular_ae μ,hp] with x hx hx'
    funext v
    have e : z v=op (ProjGenLinGroup.mk (g v)) := (unop_injective (hg v)).symm
    change z v*chart (x v)=chart (right (g v).val (x v))
    rw [e,chart_right _ _ (hx v) (hx' v)]
  rw [Measure.map_map (measurable_const_mul z) archChart_measurable,Measure.map_congr he,
    ←Measure.map_map archChart_measurable hT,hν]

theorem archChart_scale :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧
      Measure.map archChart (archWeight μ)=C • quarticArchHaarMeasure K := by
  let (v : InfinitePlace K) : SigmaFinite (weight (μ v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  let : SigmaFinite (archWeight μ) := by unfold archWeight; infer_instance
  let : SigmaFinite (Measure.map archChart (archWeight μ)) :=
    sigmaFinite_map_of_injOn _ archRegular_measurable (archRegular_ae μ) _ archChart_measurable
      archChart_continuousOn archChart_injOn
  let : (Measure.map archChart (archWeight μ)).IsMulLeftInvariant := archChart_invariant μ
  apply invariant_scale _ _ _ (NeZero.ne _)
  rw [Ne,←Measure.measure_univ_eq_zero,Measure.map_apply archChart_measurable MeasurableSet.univ,
    Set.preimage_univ,archWeight,Measure.pi_univ]
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  have h := groupMeasure_ne_zero (μ v) v.mult
  rw [Ne,←Measure.measure_univ_eq_zero,groupMeasure,Measure.map_apply chart_measurable MeasurableSet.univ,
    Set.preimage_univ] at h
  exact h

theorem archChart_cut {S : Set (ArchSource K)} (hs : MeasurableSet S) (hsub : S⊆archRegular K) :
    Measure.map archChart ((archWeight μ).restrict S)=
      (Measure.map archChart (archWeight μ)).restrict (archChart '' S) :=
  map_restrict_image_of_injOn _ (archRegular_ae μ) _ archChart_measurable
    archChart_continuousOn archChart_injOn hs hsub

def archWindow (K : Type) [Field K] : Set (ArchSource K) :=
  Set.pi Set.univ (fun v=>quarticArchStandardWindow v.Completion)

omit [NumberField K] in
theorem archWindow_regular : archWindow K ⊆ archRegular K :=
  fun x hx v=>quarticArchStandardWindow_den (x v) (hx v (Set.mem_univ _))

omit [NumberField K] in
theorem archWindow_compact : IsCompact (archWindow K) := by
  let (v : InfinitePlace K) : ProperSpace v.Completion :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
  exact isCompact_univ_pi fun _=>quarticArchStandardWindow_compact

theorem archWindow_image : archChart '' archWindow K=quarticArchSmallWindow K := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩ v _
    change chart (x v)∈quarticArchWindowPlace v.Completion
    rw [←chart_standard_image]
    exact ⟨x v,hx v (Set.mem_univ _),rfl⟩
  · intro hz
    have h (v : InfinitePlace K) : z v∈chart '' quarticArchStandardWindow v.Completion := by
      rw [chart_standard_image]
      exact hz v (Set.mem_univ _)
    choose x hx he using h
    exact ⟨x,fun v _=>hx v,funext he⟩

theorem archWindow_haar :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧
      Measure.map archChart (archWeight μ)=C • quarticArchHaarMeasure K ∧
      Measure.map archChart ((archWeight μ).restrict (archWindow K))=
        C • (quarticArchHaarMeasure K).restrict (quarticArchSmallWindow K) ∧
      (∏ v,weight (μ v) v.mult (quarticArchStandardWindow v.Completion))=
        C * quarticArchHaarMeasure K (quarticArchSmallWindow K) := by
  obtain ⟨C,h₀,h₁,hC⟩ := archChart_scale μ
  have h := archChart_cut μ archWindow_compact.isClosed.measurableSet archWindow_regular
  rw [archWindow_image,hC,Measure.restrict_smul] at h
  refine ⟨C,h₀,h₁,hC,h,?_⟩
  let (v : InfinitePlace K) : SigmaFinite (weight (μ v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  have h' := congrArg (fun ν : Measure (QuarticArchGroup K)=>ν Set.univ) h
  rw [Measure.map_apply archChart_measurable MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    archWeight,archWindow,Measure.pi_pi] at h'
  exact h'

end
end SelmerRank.QuarticPGLChart
