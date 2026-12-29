import SelmerRank.QuarticPGLChartHaar

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace
open scoped Classical ENNReal MatrixGroups Topology NumberField

namespace SelmerRank.QuarticPGLChart

section
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace F] [LocallyCompactSpace E]

theorem right_map_density_transfer (e : F ≃+* E) (he : Isometry e)
    (d : ℕ) (μ : Measure F) [μ.IsAddHaarMeasure]
    (h : ∀ (ν : Measure E) [ν.IsAddHaarMeasure] (g : GL (Fin 2) E),
      Measure.map (right g.val) (weight ν d)=weight ν d)
    (g : GL (Fin 2) F) : Measure.map (right g.val) (weight μ d)=weight μ d := by
  let f := fun (x : Fin 3→F) i=>e (x i)
  have hf : Continuous f := continuous_pi fun i=>he.continuous.comp (continuous_apply i)
  have hi : Function.Injective f := fun _ _ hx=>funext (fun i=>e.injective (congrFun hx i))
  have he' : Isometry e.symm := by
    intro a b
    rw [←he.edist_eq,e.apply_symm_apply,e.apply_symm_apply]
  let ν := μ.map e
  let : ν.IsAddHaarMeasure := e.toAddEquiv.isAddHaarMeasure_map μ he.continuous he'.continuous
  let g' := GeneralLinearGroup.map e.toRingHom g
  have ha : f ∘ right g.val=right g'.val ∘ f := by
    funext x i
    fin_cases i <;> simp [g',right,pivot,f]
  have hb : density d ∘ f=density d := by
    funext x
    have hv : den (f x)=e (den x) := by simp [den,f]
    simp only [Function.comp_apply,density,hv,he.norm_map_of_map_zero (map_zero e)]
  have hp : (Measure.pi (fun _ : Fin 3=>μ)).map f=Measure.pi (fun _ : Fin 3=>ν) :=
    Measure.pi_map_pi (μ:=fun _ : Fin 3=>μ) (f:=fun _=>e) (fun _=>he.continuous.measurable.aemeasurable)
  have hw : (weight μ d).map f=weight ν d := by
    have ht := density_map (Measure.pi (fun _ : Fin 3=>μ)) f hf.measurable (density d) (density_measurable d)
    rw [hp,hb] at ht
    exact ht.symm
  apply (hf.measurableEmbedding hi).map_injective
  rw [Measure.map_map hf.measurable (right_measurable g.val),ha,
    ←Measure.map_map (right_measurable g'.val) hf.measurable,hw,h ν g']

end

theorem map_restrict_image_of_injOn {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X)
    {U : Set X} (ha : ∀ᵐ x ∂μ,x∈U) (f : X→Y) (hf : Measurable f)
    (hc : ContinuousOn f U) (hi : InjOn f U) {S : Set X} (hs : MeasurableSet S) (hsub : S⊆U) :
    Measure.map f (μ.restrict S)=(Measure.map f μ).restrict (f '' S) := by
  have hm := hs.image_of_continuousOn_injOn (hc.mono hsub) (hi.mono hsub)
  rw [Measure.restrict_map hf hm]
  congr 1
  apply Measure.restrict_congr_set
  filter_upwards [ha] with x hx
  apply propext
  constructor
  · exact fun h=>Set.mem_image_of_mem f h
  · rintro ⟨y,hy,e⟩
    exact hi (hsub hy) hx e ▸ hy

theorem chart_continuousOn {F : Type} [NontriviallyNormedField F] :
    ContinuousOn (chart (F:=F)) (regular F) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (regular F).domRestrict chart=point := by
    funext x
    exact chart_eq x.property
  rw [he]
  exact point_continuous

theorem chart_cut {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace (PGL(Fin 2,F))ᵐᵒᵖ] [BorelSpace (PGL(Fin 2,F))ᵐᵒᵖ]
    (μ : Measure F) {d : ℕ} (hd : 0<d)
    {S : Set (Fin 3→F)} (hs : MeasurableSet S) (hsub : S⊆regular F) :
    Measure.map chart (((Measure.pi (fun _ : Fin 3=>μ)).restrict S).withDensity (density d))=
      (groupMeasure μ d).restrict (chart '' S) := by
  rw [←restrict_withDensity hs]
  exact map_restrict_image_of_injOn _ (regular_ae μ hd) _ chart_measurable
    chart_continuousOn chart_injOn hs hsub

theorem chart_standard_eq {F : Type} [NontriviallyNormedField F] (x : quarticArchWindowBox F) :
    chart (quarticArchWindowStandardCoordinates x.val)=quarticArchWindowPoint x := by
  have h : quarticArchWindowStandardCoordinates x.val∈regular F :=
    quarticArchStandardWindow_den _ ⟨x.val,x.property,rfl⟩
  rw [chart_eq h,point,quarticArchWindowPoint]
  apply congrArg op
  exact QuarticPoint.projective_mk_eq_of_smul
    (inv_ne_zero (quarticArchWindow_bottomRight_ne_zero x.val x.property))
    (quarticArchWindowStandard_matrix x.val x.property)

theorem chart_standard_image {F : Type} [NontriviallyNormedField F] :
    chart '' quarticArchStandardWindow F=quarticArchWindowPlace F := by
  ext g
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨⟨x,hx⟩,(chart_standard_eq ⟨x,hx⟩).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x.val,x.property,rfl⟩,chart_standard_eq x⟩

theorem chart_standard_cut {F : Type} [NontriviallyNormedField F] [ProperSpace F]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (PGL(Fin 2,F))ᵐᵒᵖ] [BorelSpace (PGL(Fin 2,F))ᵐᵒᵖ]
    (μ : Measure F) {d : ℕ} (hd : 0<d) :
    Measure.map chart (((Measure.pi (fun _ : Fin 3=>μ)).restrict
      (quarticArchStandardWindow F)).withDensity (density d))=
      (groupMeasure μ d).restrict (quarticArchWindowPlace F) := by
  rw [chart_cut μ hd quarticArchStandardWindow_compact.isClosed.measurableSet
    (fun x hx=>quarticArchStandardWindow_den x hx),chart_standard_image]

end SelmerRank.QuarticPGLChart
