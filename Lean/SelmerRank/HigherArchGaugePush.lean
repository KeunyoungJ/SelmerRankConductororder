import SelmerRank.HigherArchTorusBoxes

/-! A quotient chart has additive pushforward dominated by the
archimedean gauge with arbitrarily small multiplicative slack. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice CubicWeilArch CubicWeilUnfold
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

theorem torus_gauge {G : Type} [MeasurableSpace G]
    (Q : TorusFormula d m n) (μ : Measure G) [SFinite μ]
    (Y : TorusArch K × G × TorusArch K → CubicWeilUnfold.Arch m K × CubicWeilUnfold.Arch n K)
    (hY : MeasurePreserving Y ((PfaffianWeilTorus.archMeasure K).prod
      (μ.prod (PfaffianWeilTorus.archMeasure K))) ((archGauge K m).prod (archGauge K n)))
    (p : Space d K → G) (hp : Measurable p) (hi : InjOn p (pointDomain Q K))
    (h : ∀ a g b a' t b', t ∈ pointDomain Q K → Y (a,g,b) = unitRows Q (a',t,b') →
      a = a' ∧ g = p t ∧ ∃ c : TorusArch K, c*b=b' ∧
        ∀ d e, Y (a,g,d) = unitRows Q (a',t,e) → c*d=e)
    (hA : ∀ {R : Type} [CommRing R], Q.A (0 : Fin d → R) = 1)
    (hB : ∀ {R : Type} [CommRing R], Q.B (0 : Fin d → R) = 1)
    (L : (Axis d → mixedSpace K) →L[ℝ] (Axis d → mixedSpace K))
    (hL : HasStrictFDerivAt (inputChart Q) L (mixedBase K d)) (hd : |L.det| = 1)
    (η : ℝ≥0) (hη : 1 < η) (U₀ : Set (Space d K)) (hU₀ : U₀ ∈ 𝓝 0)
    (hU₀' : U₀ ⊆ pointDomain Q K) :
    ∃ P : Set (mixedSpace K), ∃ U : Set (Space d K),
      P ∈ 𝓝 1 ∧ U ∈ 𝓝 0 ∧ IsCompact P ∧ IsCompact U ∧ U ⊆ U₀ ∧
      (∀ a ∈ P, CubicWeilUnit.Regular (mixedTuple a)) ∧
      (volume.restrict U).map p ≤ (η:ℝ≥0∞)^4 • μ ∧
      (fun x : mixedSpace K × Space d K × mixedSpace K => inputRows Q x.1 x.2.1 x.2.2) ''
        (P ×ˢ (U ×ˢ P)) ∈ 𝓝 (blockRows Q.index (inputChart Q (mixedBase K d))) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : SigmaFinite (volume : Measure (Space d K)) := inferInstanceAs
    (SigmaFinite (Measure.pi (fun _ : Fin d => (volume : Measure (mixedSpace K)))))
  have he : (1 : ℝ≥0∞) < η := by exact_mod_cast hη
  obtain ⟨V,hV,hv⟩ := input_rect Q hA hB L hL hd η hη
  obtain ⟨T,hT,ht⟩ := torus_upper (K:=K) η he
  obtain ⟨P,U,hP,hU,hpc,huc,hus,hps,hbox⟩ := torus_boxes V hV U₀ hU₀ _ (inter_mem hT regular_torus_nhds)
  have hr : ∀ a ∈ P, CubicWeilUnit.Regular (mixedTuple a) := fun _ ha => (hps ha).2
  have hl (S : Set (Space d K)) (hs : S ⊆ U) (hm : MeasurableSet S) :=
    hv P P S hpc.measurableSet hpc.measurableSet hm (fun _ hx => hbox ⟨hs hx.1,hx.2⟩)
  have hmain := hl U Subset.rfl huc.measurableSet
  refine ⟨P,U,hP,hU,hpc,huc,hus,hr,?_,hmain.2.2.2 (input_box_nhds P P U hP hP hU)⟩
  have hpn := (Measure.measure_pos_of_mem_nhds volume hP).ne'
  refine torus_push_measurable volume μ _ _ p hp U P P huc.measurableSet hpn hpc.measure_lt_top.ne
    hpn hpc.measure_lt_top.ne _ (zero_lt_one.trans he).ne' ENNReal.coe_ne_top
    (fun x => inputRows Q x.1 x.2.1 x.2.2)
    (fun E hE => (hl _ inter_subset_right ((hp hE).inter huc.measurableSet)).1)
    hmain.2.2.1 (fun S hs hm => (hl S hs hm).2.1) ?_
  intro E hE
  rw [←pair_density_eq]
  have hs : p ⁻¹' E ∩ U ⊆ pointDomain Q K := inter_subset_right.trans (hus.trans hU₀')
  have hh := torus_image_bound Q μ Y hY p (p ⁻¹' E ∩ U) P P E hpc.measurableSet hpc.measurableSet
    hE hr hr (hl _ inter_subset_right ((hp hE).inter huc.measurableSet)).1 (hi.mono hs)
    (Set.image_subset_iff.mpr inter_subset_left) (fun a g b a' t b' ht' => h a g b a' t b' (hs ht'))
  have htr := ht P (hps.trans inter_subset_left) hpc.measurableSet
  rw [torus_val_image P hpc.measurableSet] at htr
  exact hh.trans (mul_le_mul' htr (mul_le_mul' le_rfl htr))

theorem gauge_push_four (η : ℝ≥0) (hη : 1 < η) (U₀ : Set (Space 18 K)) (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ P : Set (mixedSpace K), ∃ U : Set (Space 18 K),
      P ∈ 𝓝 1 ∧ U ∈ 𝓝 0 ∧ IsCompact P ∧ IsCompact U ∧ U ⊆ U₀ ∩ pointDomain torusFour K ∧
      (∀ a ∈ P, CubicWeilUnit.Regular (mixedTuple a)) ∧
      (volume.restrict U).map pointFour ≤ (η:ℝ≥0∞)^4 • QuadricWeilBeta.gauge K ∧
      (fun x : mixedSpace K × Space 18 K × mixedSpace K => inputRows torusFour x.1 x.2.1 x.2.2) ''
        (P ×ˢ (U ×ˢ P)) ∈ 𝓝 (blockRows torusFour.index (inputChart torusFour (mixedBase K 18))) := by
  let : SFinite (QuadricWeilBeta.gauge K) := by unfold QuadricWeilBeta.gauge WeilBeta.archMeasure; infer_instance
  obtain ⟨h₁,_,hp,hi⟩ := point_four (K:=K)
  obtain ⟨L,hL,hd⟩ := input_four (K:=K)
  exact torus_gauge torusFour _ _ borel_four_preserving _ hp hi unit_fiber_four
    (@QuadricIntegralChart.A_zero) (@QuadricIntegralChart.B_zero)
    L hL hd η hη _ (inter_mem hU₀ h₁) inter_subset_right
theorem gauge_push_five (η : ℝ≥0) (hη : 1 < η) (U₀ : Set (Space 48 K)) (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ P : Set (mixedSpace K), ∃ U : Set (Space 48 K),
      P ∈ 𝓝 1 ∧ U ∈ 𝓝 0 ∧ IsCompact P ∧ IsCompact U ∧ U ⊆ U₀ ∩ pointDomain torusFive K ∧
      (∀ a ∈ P, CubicWeilUnit.Regular (mixedTuple a)) ∧
      (volume.restrict U).map pointFive ≤ (η:ℝ≥0∞)^4 • PfaffianWeilBeta.gauge K ∧
      (fun x : mixedSpace K × Space 48 K × mixedSpace K => inputRows torusFive x.1 x.2.1 x.2.2) ''
        (P ×ˢ (U ×ˢ P)) ∈ 𝓝 (blockRows torusFive.index (inputChart torusFive (mixedBase K 48))) := by
  let : SFinite (PfaffianWeilBeta.gauge K) := by unfold PfaffianWeilBeta.gauge WeilBeta.archMeasure; infer_instance
  obtain ⟨h₁,_,hp,hi⟩ := point_five (K:=K)
  obtain ⟨L,hL,hd⟩ := input_five (K:=K)
  exact torus_gauge torusFive _ _ borel_five_preserving _ hp hi unit_fiber_five
    (@PfaffianIntegralChart.A_zero) (@PfaffianIntegralChart.B_zero)
    L hL hd η hη _ (inter_mem hU₀ h₁) inter_subset_right

end SelmerRank.HigherSiegel
