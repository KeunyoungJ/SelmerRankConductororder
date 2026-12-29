import SelmerRank.QuarticPGLChartChangeOfVariables

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite
open scoped Classical ENNReal MatrixGroups Topology

namespace SelmerRank.QuarticPGLChart
theorem real_det (L : (Fin 3→ℝ)→L[ℝ](Fin 3→ℝ)) : |(L.restrictScalars ℝ).det|=‖L.det‖^1 := by
  rw [pow_one,Real.norm_eq_abs]
  rfl

theorem complex_det (L : (Fin 3→ℂ)→L[ℂ](Fin 3→ℂ)) : |(L.restrictScalars ℝ).det|=‖L.det‖^2 := by
  rw [complexContinuousLinearMap_realDet,abs_of_nonneg (sq_nonneg _)]


theorem invariant_scale {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (μ ν : Measure G)
    [SigmaFinite μ] [SigmaFinite ν] [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant]
    (hμ : μ≠0) (hν : ν≠0) :
    ∃ C : ℝ≥0∞, C≠0 ∧ C≠⊤ ∧ μ=C • ν := by
  obtain ⟨V,_,_,hV,hV'⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ
    (pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hν))
  obtain ⟨W,_,_,hW,hW'⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ
    (pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hμ))
  let C := μ V/ν V
  have h : μ=C • ν := measure_eq_div_smul μ ν hV.ne' hV'.ne
  refine ⟨C,?_,?_,h⟩
  · intro hz
    exact hμ (by rw [h,hz,zero_smul])
  · intro ht
    have he : μ W=⊤ * ν W := by rw [h,ht,Measure.smul_apply,smul_eq_mul]
    by_cases hz : ν W=0
    · exact hW.ne' (by rw [he,hz,mul_zero])
    · exact hW'.ne (by rw [he,ENNReal.top_mul hz])

theorem sigmaFinite_map_of_injOn {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X) [SigmaFinite μ]
    {s : Set X} (hs : MeasurableSet s) (ha : ∀ᵐ x ∂μ,x∈s)
    (f : X→Y) (hf : Measurable f) (hc : ContinuousOn f s) (hi : InjOn f s) :
    SigmaFinite (μ.map f) := by
  have he := map_comap_subtype_coe hs μ
  rw [Measure.restrict_eq_self_of_ae_mem ha] at he
  let ν := μ.comap ((↑) : s→X)
  have : SigmaFinite ν := SigmaFinite.of_map ν measurable_subtype_coe.aemeasurable
    (by rw [show ν.map Subtype.val=μ from he];infer_instance)
  have hem := ContinuousOn.measurableEmbedding hs hc hi
  have hh : μ.map f=ν.map (s.domRestrict f) := by
    conv_lhs => rw [←he,Measure.map_map hf measurable_subtype_coe]
    rfl
  rw [hh]
  exact hem.sigmaFinite_map


section
variable {F : Type} [NontriviallyNormedField F]

def regular (F : Type) [NontriviallyNormedField F] : Set (Fin 3→F) := {x | den x≠0}

theorem regular_open : IsOpen (regular F) :=
  isOpen_ne_fun (by unfold den; fun_prop : Continuous (den (F:=F))) continuous_const

theorem mat_det_ne (x : regular F) : (mat x.val).det≠0 := by
  rw [mat_det]
  exact x.property

def lift (x : regular F) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero (mat x.val) (mat_det_ne x)

def point (x : regular F) : (PGL(Fin 2,F))ᵐᵒᵖ :=
  op (ProjGenLinGroup.mk (lift x))

def chart (x : Fin 3→F) : (PGL(Fin 2,F))ᵐᵒᵖ :=
  if hx : x∈regular F then point ⟨x,hx⟩ else 1

theorem point_continuous : Continuous (point (F:=F)) := by
  have hc : Continuous (fun x : regular F=>mat x.val) := by
    have he (i : Fin 3) : Continuous (fun x : regular F=>x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact he 0
    · exact he 1
    · exact he 2
    · exact continuous_const
  have h : Continuous (lift (F:=F)) := by
    apply Units.continuous_iff.mpr
    refine ⟨hc,?_⟩
    simp_rw [GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv]
    exact (hc.matrix_det.inv₀ mat_det_ne).smul hc.matrix_adjugate
  exact MulOpposite.opHomeomorph.continuous.comp (projectiveGL_mk_continuous.comp h)

theorem point_injective : Function.Injective (point (F:=F)) := by
  intro x y h
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (op_injective h)
  have he : mat y.val=(u:F) • mat x.val := by
    apply Matrix.ext
    intro i j
    change (lift y).val i j=_
    rw [←hu,generalLinear_right_scalar_entry]
    rfl
  have h1 : (u:F)=1 := by
    have h11 := congrArg (fun M=>M 1 1) he
    simpa [mat,quarticProjectiveChartMatrix] using h11.symm
  rw [h1,one_smul] at he
  exact Subtype.ext (mat_inj he.symm)

theorem chart_eq {x : Fin 3→F} (hx : x∈regular F) : chart x=point ⟨x,hx⟩ :=
  dite_eq_left hx

theorem chart_injOn : InjOn (chart (F:=F)) (regular F) := by
  intro x hx y hy h
  rw [chart_eq hx,chart_eq hy] at h
  exact congrArg Subtype.val (point_injective h)

theorem chart_right (g : GL (Fin 2) F) (x : Fin 3→F) (hx : x∈regular F)
    (hp : pivot g.val x≠0) :
    chart (right g.val x)=op (ProjGenLinGroup.mk g)*chart x := by
  have hy : right g.val x∈regular F :=
    (den_right _ _ hp).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp))
      (mul_ne_zero hx g.det_ne_zero))
  rw [chart_eq hy,chart_eq hx,point,point,←op_mul,←map_mul]
  apply congrArg op
  exact QuarticPoint.projective_mk_eq_of_smul (inv_ne_zero hp) (mat_right _ _ hp)


variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace (PGL(Fin 2,F))ᵐᵒᵖ] [BorelSpace (PGL(Fin 2,F))ᵐᵒᵖ]

theorem chart_measurable : Measurable (chart (F:=F)) := by
  have hc : ContinuousOn (chart (F:=F)) (regular F) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (regular F).domRestrict chart=point := by
      funext x
      exact chart_eq x.property
    rw [he]
    exact point_continuous
  have he : chart (F:=F)=(regular F).piecewise chart (fun _=>1) := by
    funext x
    by_cases hx : x∈regular F <;> simp [hx,chart]
  rw [he]
  exact hc.measurable_piecewise continuous_const.continuousOn regular_open.measurableSet


end

section
variable {F : Type} [NontriviallyNormedField F]
variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace (PGL(Fin 2,F))ᵐᵒᵖ] [BorelSpace (PGL(Fin 2,F))ᵐᵒᵖ]

def weight (μ : Measure F) (d : ℕ) : Measure (Fin 3→F) :=
  (Measure.pi (fun _ : Fin 3=>μ)).withDensity (density d)

def groupMeasure (μ : Measure F) (d : ℕ) : Measure (PGL(Fin 2,F))ᵐᵒᵖ :=
  (weight μ d).map chart

omit [MeasurableSpace (PGL(Fin 2,F))ᵐᵒᵖ] [BorelSpace (PGL(Fin 2,F))ᵐᵒᵖ] in
theorem regular_ae (μ : Measure F) {d : ℕ} (hd : 0<d) :
    ∀ᵐ x ∂weight μ d,x∈regular F := by
  apply (ae_withDensity_iff (density_measurable d)).mpr
  exact Eventually.of_forall (fun x hx he=>hx (by
    change den x=0 at he
    simp [density,he,Nat.ne_of_gt hd]))

theorem groupMeasure_invariant (μ : Measure F) [SigmaFinite μ] [NullSingletonClass μ]
    {d : ℕ} (hd : 0<d)
    (hinv : ∀ g : GL (Fin 2) F,Measure.map (right g.val) (weight μ d)=weight μ d) :
    (groupMeasure μ d).IsMulLeftInvariant := by
  constructor
  intro z
  obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective z.unop
  have he : z=op (ProjGenLinGroup.mk g) := (unop_injective hg).symm
  have h : (fun y=>z*y) ∘ chart =ᵐ[weight μ d] chart ∘ right g.val := by
    have hp : ∀ᵐ x ∂weight μ d,x∈domain g.val :=
      (ae_withDensity_iff (density_measurable d)).mpr <|
        (domain_ae _ g.det_ne_zero μ).mono (fun _ hx _=>hx)
    filter_upwards [regular_ae μ hd,hp] with x hx hx'
    exact he ▸ (chart_right g x hx hx').symm
  unfold groupMeasure
  rw [Measure.map_map (measurable_const_mul z) chart_measurable,
    Measure.map_congr h,←Measure.map_map chart_measurable (right_measurable g.val),hinv]

theorem groupMeasure_ne_zero [LocallyCompactSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] (d : ℕ) :
    groupMeasure μ d≠0 := by
  rw [Ne,←Measure.measure_univ_eq_zero,groupMeasure,Measure.map_apply chart_measurable MeasurableSet.univ,
    Set.preimage_univ,weight,withDensity_apply_eq_zero (density_measurable d),Set.inter_univ]
  have hsub : regular F ⊆ {x | density d x≠0} := by
    intro x hx
    have hn : 0<‖den x‖ := norm_pos_iff.mpr hx
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0<‖den x‖⁻¹^(2*d))).ne'
  have hm : (regular F).Nonempty := ⟨![1,0,0],by simp [regular,den]⟩
  exact (lt_of_lt_of_le (regular_open.measure_pos _ hm) (measure_mono hsub)).ne'

theorem groupMeasure_sigmaFinite [CompleteSpace F] (μ : Measure F) [SigmaFinite μ]
    {d : ℕ} (hd : 0<d) : SigmaFinite (groupMeasure μ d) := by
  have : SigmaFinite (weight μ d) := SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  apply sigmaFinite_map_of_injOn _ regular_open.measurableSet (regular_ae μ hd) _ chart_measurable _ chart_injOn
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (regular F).domRestrict chart=point := by
    funext x
    exact chart_eq x.property
  rw [he]
  exact point_continuous

theorem groupMeasure_scale [CompleteSpace F] [LocallyCompactSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {d : ℕ} (hd : 0<d)
    (hinv : ∀ g : GL (Fin 2) F,Measure.map (right g.val) (weight μ d)=weight μ d)
    (ν : Measure (PGL(Fin 2,F))ᵐᵒᵖ) [ν.IsHaarMeasure] :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧ groupMeasure μ d=C • ν := by
  let : SecondCountableTopology (PGL(Fin 2,F))ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SigmaFinite (groupMeasure μ d) := groupMeasure_sigmaFinite μ hd
  let : (groupMeasure μ d).IsMulLeftInvariant := groupMeasure_invariant μ hd hinv
  exact invariant_scale _ _ (groupMeasure_ne_zero μ d) (NeZero.ne ν)

end

theorem real_scale [MeasurableSpace (PGL(Fin 2,ℝ))ᵐᵒᵖ] [BorelSpace (PGL(Fin 2,ℝ))ᵐᵒᵖ]
    (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    (ν : Measure (PGL(Fin 2,ℝ))ᵐᵒᵖ) [ν.IsHaarMeasure] :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧ groupMeasure μ 1=C • ν :=
  groupMeasure_scale μ (by decide) (fun g=>right_map_density g 1 real_det μ) ν

theorem complex_scale [MeasurableSpace (PGL(Fin 2,ℂ))ᵐᵒᵖ] [BorelSpace (PGL(Fin 2,ℂ))ᵐᵒᵖ]
    (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (ν : Measure (PGL(Fin 2,ℂ))ᵐᵒᵖ) [ν.IsHaarMeasure] :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧ groupMeasure μ 2=C • ν :=
  groupMeasure_scale μ (by decide) (fun g=>right_map_density g 2 complex_det μ) ν


end SelmerRank.QuarticPGLChart
