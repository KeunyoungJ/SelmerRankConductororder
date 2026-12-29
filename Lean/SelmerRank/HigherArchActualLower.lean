import SelmerRank.HigherArchSectionCut
import SelmerRank.HigherArchOutputLower
import SelmerRank.HigherArchGaugeLower
import SelmerRank.HigherArchOrbitLower
import SelmerRank.HigherArchActualArea

/-! Area bounds for the actual inverse-orbit projection, with the
determinant of the identity chart at every real and complex place. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open TopologicalSpace MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice HigherWeilFiberVolume
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K] {d m : ℕ}

theorem arch_polish (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A] : PolishSpace A := by
  let : UniformSpace A := IsTopologicalGroup.rightUniformSpace A
  let : IsRightUniformGroup A := ⟨rfl⟩
  let : CompleteSpace A := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace A
  let : (_root_.uniformity A).IsCountablyGenerated := by
    rw [IsRightUniformGroup.uniformity_eq]
    infer_instance
  let : IsCompletelyMetrizableSpace A := IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  infer_instance

theorem actual_area_lower {G : Type} [Group G] [MulAction G (Vectors K d)]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [SFinite μ] (S : OrbitSections K d)
    (T : Set (G × ArchPair K)) (hT : MeasurableSet T) (hf : ContinuousOn (inverseOrbit S) T)
    (p : Space m K → G) (hp : Measurable p) (D : Set (Space m K)) (P : Formula m d)
    (J : ℚ) (hJ : J ≠ 0)
    (hchart : ∀ g (η : ℝ≥0), 1 < η → ∀ U₀ ∈ 𝓝 (0 : Space m K),
      ∃ U ∈ 𝓝 (0 : Space m K), IsCompact U ∧ U ⊆ U₀ ∩ D ∧
        (fun t => p t * g) '' U ∈ 𝓝 g ∧
        μ.restrict ((fun t => p t * g) '' U) ≤ (η:ℝ≥0∞)^4 • (volume.restrict U).map (fun t => p t * g))
    (hcut : ∀ x ∈ T, ∀ c : ℝ≥0, (c:ℝ≥0∞) < ENNReal.ofReal (‖(J:ℝ)‖^Module.finrank ℚ K) →
      ∃ U ∈ 𝓝 ((0 : Space m K),x.2), InjOn (chartOutput P S) U ∧
        ∀ R ⊆ U, c * volume R ≤ volume (chartOutput P S '' R))
    (heq : ∀ t ∈ D, ∀ z, chartOutput P S (t,z) = vectorCoords ((p t)⁻¹ • sectionAt S z))
    (hlinear : ∀ g : G, ∃ e : (Index d K → ℝ) ≃L[ℝ] (Index d K → ℝ),
      MeasurePreserving e volume volume ∧
      ∀ x : Vectors K d, e (vectorCoords x) = vectorCoords (g • x)) :
    ENNReal.ofReal ‖J‖ ^ Module.finrank ℚ K * (μ.prod volume) T ≤
      (∫⁻ y, HigherWeilFiberVolume.count (inverseOrbit S) T y ∂volume) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : SigmaFinite (volume : Measure (Space m K)) := inferInstanceAs
    (SigmaFinite (Measure.pi (fun _ : Fin m => (volume : Measure (mixedSpace K)))))
  let j := (‖(J:ℝ)‖^Module.finrank ℚ K).toNNReal
  have hj : 0 < j := Real.toNNReal_pos.mpr (pow_pos (norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hJ)) _)
  have he : ENNReal.ofReal ‖J‖ ^ Module.finrank ℚ K = (j:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [he]
  let : BorelSpace (mixedSpace K) := inferInstance
  let : BorelSpace (ArchPair K) := inferInstance
  let : PolishSpace (mixedSpace K) := inferInstance
  let : PolishSpace (ArchPair K) := by constructor
  refine orbit_area_lower volume μ volume volume _ T hT hf p D (chartOutput P S) j hj ?_ ?_ ?_
  · intro g η hη U₀ hu
    obtain ⟨U,hU,hc,hs,hn,hpush⟩ := hchart g η hη U₀ hu
    exact ⟨U,hU,hc.measurableSet,hs,hn,hp.mul measurable_const,hpush⟩
  · intro x hx c h
    exact hcut x hx c (by change (c:ℝ≥0∞) < j; exact_mod_cast h)
  · intro g
    obtain ⟨e,hm,h⟩ := hlinear g⁻¹
    refine ⟨e,e.injective,fun R => ?_,fun t ht z => ?_⟩
    · have hme : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      exact (congrArg (fun μ => μ (e '' R)) hm.map_eq.symm).trans (by rw [hme.map_apply,Set.preimage_image_eq _ e.injective])
    · rw [heq t ht,h,inverseOrbit,_root_.mul_inv_rev,mul_smul]


theorem actual_area_lower_four (hW : WeilPGL2Input K) (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (T : Set (QuadricWeilBeta.Arch K × ArchPair K)) (hT : MeasurableSet T)
    (hs : ∀ x ∈ T, mixedPair x.2 ∈ tupleBase σ)
    (hf : ContinuousOn (inverseOrbit (sectionsFour σ b)) T) :
    ENNReal.ofReal ‖QuadricWeilCalibration.sectionJacobian‖ ^ Module.finrank ℚ K *
        ((QuadricWeilBeta.gauge K).prod volume) T ≤
      (∫⁻ y, HigherWeilFiberVolume.count (inverseOrbit (sectionsFour σ b)) T y ∂volume) :=
  by
    let : PolishSpace (QuadricWeilBeta.Arch K) := arch_polish _
    let : (QuadricWeilBeta.gauge K).IsHaarMeasure := QuadricWeilBeta.gauge_haar hW
    exact actual_area_lower _ (sectionsFour σ b) T hT hf pointFour (point_four (K:=K)).2.2.1
      (pointDomain torusFour K) HigherWeilLocalCharts.four _
      QuadricWeilCalibration.sectionJacobian_ne (gauge_lower_chart_four hW)
      (fun x hx c hc => output_cut_lower_four σ b x.2 (hs x hx) c hc)
      (fun t ht z => chart_output_four _ t z ht) output_four_linear

theorem actual_area_lower_five (hW : WeilPGL2Input K) (T : Set (PfaffianWeilBeta.Arch K × ArchPair K))
    (hT : MeasurableSet T) (hf : ContinuousOn (inverseOrbit (sectionsFive K)) T) :
    ENNReal.ofReal ‖PfaffianWeilSection.sectionJacobian‖ ^ Module.finrank ℚ K *
        ((PfaffianWeilBeta.gauge K).prod volume) T ≤
      (∫⁻ y, HigherWeilFiberVolume.count (inverseOrbit (sectionsFive K)) T y ∂volume) :=
  by
    let : PolishSpace (PfaffianWeilBeta.Arch K) := arch_polish _
    let : (PfaffianWeilBeta.gauge K).IsHaarMeasure := PfaffianWeilBeta.gauge_haar hW
    exact actual_area_lower _ (sectionsFive K) T hT hf pointFive (point_five (K:=K)).2.2.1
      (pointDomain torusFive K) HigherWeilLocalCharts.five _
      PfaffianWeilSection.sectionJacobian_ne (gauge_lower_chart_five hW)
      (fun x _ c hc => output_cut_lower_five x.2 c hc)
      (fun t ht z => chart_output_five _ t z ht) output_five_linear

end SelmerRank.HigherSiegel

