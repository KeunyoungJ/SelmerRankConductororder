import SelmerRank.HigherArchSectionCut
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice HigherWeilRepresentation
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K] {d m : ℕ}

theorem mixed_cut_lower (f : RealPlaces K → (Axis m → ℝ) → Axis m → ℝ)
    (g : ComplexPlaces K → (Axis m → ℂ) → Axis m → ℂ) (x : Axis m → mixedSpace K)
    (J : ℚ) (hJ : J ≠ 0)
    (hf : ∀ v, ∃ L : (Axis m → ℝ) →L[ℝ] (Axis m → ℝ),
      HasStrictFDerivAt (f v) L ((placeEquiv K _ x).1 v) ∧ L.det = (J:ℝ))
    (hg : ∀ v, ∃ L : (Axis m → ℂ) →L[ℂ] (Axis m → ℂ),
      HasStrictFDerivAt (g v) L ((placeEquiv K _ x).2 v) ∧ L.det = (J:ℂ))
    (c : ℝ≥0) (hc : (c:ℝ≥0∞) < ENNReal.ofReal (‖(J:ℝ)‖^Module.finrank ℚ K)) :
    ∃ U ∈ 𝓝 x, Set.InjOn (mixedMap f g) U ∧
      ∀ T ⊆ U, c * volume T ≤ volume (mixedMap f g '' T) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : BorelSpace (mixedSpace K) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Axis m → mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Axis m => (volume : Measure (mixedSpace K)))
  obtain ⟨L,hL,hd⟩ := mixed_derivative f g x J hf hg
  have hz : L.det ≠ 0 := by
    rw [← abs_ne_zero,hd]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Rat.cast_ne_zero.mpr hJ))
  obtain ⟨U,hU,hv⟩ := chart_image_ge volume _ _ _ hL c (hd.symm ▸ hc)
  let A := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr
    (show LinearMap.det L.toLinearMap ≠ 0 from hz))).toContinuousLinearEquiv
  have he : A.toContinuousLinearMap = L :=
    ContinuousLinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply _ v
  have hA : HasStrictFDerivAt (mixedMap f g) A.toContinuousLinearMap x := he.symm ▸ hL
  let e := hA.toOpenPartialHomeomorph (mixedMap f g)
  refine ⟨_,inter_mem hU (e.open_source.mem_nhds hA.mem_toOpenPartialHomeomorph_source),
    e.injOn.mono inter_subset_right,fun T hT => hv T (hT.trans inter_subset_left)⟩

theorem output_cut_lower (P : Formula m d) (S : OrbitSections K d) (p : ArchPair K) (J : ℚ) (hJ : J ≠ 0)
    (hr : ∀ v, ∃ L : (Axis m → ℝ) →L[ℝ] (Axis m → ℝ),
      HasStrictFDerivAt (P.chart (S.real v)) L (base m ![p.1.1 v,p.2.1 v]) ∧ L.det = (J:ℝ))
    (hc : ∀ v, ∃ L : (Axis m → ℂ) →L[ℂ] (Axis m → ℂ),
      HasStrictFDerivAt (P.chart (S.complex v)) L (base m ![p.1.2 v,p.2.2 v]) ∧ L.det = (J:ℂ))
    (c : ℝ≥0) (h : (c:ℝ≥0∞) < ENNReal.ofReal (‖(J:ℝ)‖^Module.finrank ℚ K)) :
    ∃ U ∈ 𝓝 ((0 : Space m K),p), InjOn (chartOutput P S) U ∧
      ∀ T ⊆ U, c * volume T ≤ volume (chartOutput P S '' T) := by
  have h₁ (v : RealPlaces K) : (placeEquiv K (Axis m) (outputBase m p)).1 v = base m ![p.1.1 v,p.2.1 v] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  have h₂ (v : ComplexPlaces K) : (placeEquiv K (Axis m) (outputBase m p)).2 v = base m ![p.1.2 v,p.2.2 v] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  obtain ⟨U,hu,hi,hv⟩ := mixed_cut_lower (fun v => P.chart (S.real v)) (fun v => P.chart (S.complex v))
    (outputBase m p) J hJ (fun v => by rw [h₁]; exact hr v) (fun v => by rw [h₂]; exact hc v) c h
  let a := axisSource K m
  let b := (axisTarget K P.index).trans (coords d K).toHomeomorph.toMeasurableEquiv
  have hb : MeasurePreserving b volume volume :=
    coords_measurePreserving.comp (axisTarget_preserving K P.index)
  have ha : Continuous a.symm := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => fin_cases i
               · exact continuous_snd.fst
               · exact continuous_snd.snd
  have he : a.symm (0,p) = outputBase m p := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  refine ⟨a.symm ⁻¹' U,ha.continuousAt (he.symm ▸ hu),?_⟩
  constructor
  · intro x hx y hy he
    exact a.symm.injective (hi hx hy (b.injective he))
  · intro T hT
    have h := hv (a.symm '' T) (Set.image_subset_iff.mpr hT)
    change c * volume T ≤ volume ((b ∘ outputChart P S ∘ a.symm) '' T)
    rw [Set.image_comp, Set.image_comp, ←hb.map_eq, b.map_apply,
      Set.preimage_image_eq _ b.injective, ←(axisSource_preserving K m).map_eq, a.map_apply]
    rw [show a ⁻¹' T = a.symm '' T by
      ext x
      exact ⟨fun hx => ⟨a x,hx,a.symm_apply_apply x⟩, by rintro ⟨y,hy,rfl⟩; simpa using hy⟩]
    exact h

theorem output_cut_lower_four (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (p : ArchPair K) (hp : mixedPair p ∈ tupleBase σ)
    (c : ℝ≥0) (hc : (c:ℝ≥0∞) < ENNReal.ofReal
      (‖(QuadricWeilCalibration.sectionJacobian:ℝ)‖^Module.finrank ℚ K)) :
    ∃ U ∈ 𝓝 ((0 : Space 18 K),p), InjOn (chartOutput HigherWeilLocalCharts.four (sectionsFour σ b)) U ∧
      ∀ T ⊆ U, c * volume T ≤ volume (chartOutput HigherWeilLocalCharts.four (sectionsFour σ b) '' T) := by
  refine output_cut_lower _ _ _ _ QuadricWeilCalibration.sectionJacobian_ne ?_
    (fun _ => section_chart_four _) c hc
  intro v
  have h := hp v.val (mem_univ _)
  change mixedPair p v.val ∈ placeBase v.val (σ v.val) at h
  rw [base_real _ v.property] at h
  have h' : (![p.1.1 v,p.2.1 v] : Fin 2 → ℝ) ∈ realBase (σ v.val) := by
    change QuarticArchChart.coords (Completion.ringEquivRealOfIsReal v.property) 2 (mixedPair p v.val) ∈ realBase (σ v.val) at h
    convert h using 1
    funext i
    fin_cases i <;> simp [QuarticArchChart.coords,mixedPair,archCompletionOfMixed,v.property]
  by_cases hs : σ v.val = true
  · have ht : threeReal (p.1.1 v) (p.2.1 v) := of_decide_eq_true (h'.2.trans hs)
    simp only [sectionsFour,hs,ite_true]
    exact root_chart _ _ ht
  · simp only [sectionsFour,ite_eq_right hs]
    exact section_chart_four _

theorem output_cut_lower_five (p : ArchPair K) (c : ℝ≥0)
    (hc : (c:ℝ≥0∞) < ENNReal.ofReal (‖(PfaffianWeilSection.sectionJacobian:ℝ)‖^Module.finrank ℚ K)) :
    ∃ U ∈ 𝓝 ((0 : Space 48 K),p), InjOn (chartOutput HigherWeilLocalCharts.five (sectionsFive K)) U ∧
      ∀ T ⊆ U, c * volume T ≤ volume (chartOutput HigherWeilLocalCharts.five (sectionsFive K) '' T) :=
  output_cut_lower _ _ _ _ PfaffianWeilSection.sectionJacobian_ne
    (fun _ => section_chart_five _) (fun _ => section_chart_five _) c hc
end SelmerRank.HigherSiegel
