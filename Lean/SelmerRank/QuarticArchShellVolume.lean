import SelmerRank.QuarticArchMixedHaar

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.QuarticPGLChart SelmerRank.QuarticPoint
open scoped Classical ENNReal MatrixGroups Topology NumberField BigOperators

namespace SelmerRank.QuarticArchChart

attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel
attribute [local instance] completionProper completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K]

def actualCut (D : Set (ArchPair K)) (σ b : ArchSectionLabels K)
    (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) : Set (ArchQuarticMixed K) :=
  {z | ∃ p∈D,∃ hp : SelmerRank.archRegular p,
    archActualWindow σ b p hp t ht g (archQuarticOfMixed z)}

def labels (σ : ArchSectionLabels K) (b : ArchSectionIndex σ) : ArchSectionLabels K :=
  fun v=>(b v).val

omit [NumberField K] in
theorem labels_injective (σ : ArchSectionLabels K) : Function.Injective (labels σ) :=
  fun _ _ h=>funext fun v=>Subtype.ext (congrFun h v)

theorem actualCut_empty (D : Set (ArchPair K)) (σ b : ArchSectionLabels K)
    (hb : b∉Set.range (labels σ)) (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) :
    actualCut D σ b t ht g=∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro z ⟨p,_,hp,c,rfl,rfl,_⟩
  exact hb ⟨c,rfl⟩

theorem actualCut_eq (D : Set (ArchPair K)) (hD : ∀ p∈D,SelmerRank.archRegular p)
    (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) :
    actualCut D σ (labels σ b) t ht g=mixedVector 5 ⁻¹'
      ((tuplePair ⁻¹' (mixedPair '' D)) ∩ tupleWindow σ (labels σ b) t (translate g)) := by
  ext z
  let y := mixedVector 5 z
  constructor
  · rintro ⟨p,hp,hreg,h⟩
    have he : tuplePair y=mixedPair p := by
      funext v i
      fin_cases i
      · exact (archActualWindow_invariants h v).1
      · exact (archActualWindow_invariants h v).2
    refine ⟨⟨p,hp,he.symm⟩,(tupleWindow_iff_section σ b t ht g y).mpr ?_⟩
    rw [he]
    refine ⟨(tupleBase_iff _ _).mpr ⟨mixedPair_regular hreg,?_⟩,?_⟩
    · obtain ⟨_,hs,_⟩ := h
      exact hs
    · have ha := (archSectionWindow_iff_actual σ _ p hreg t ht g _).mpr h
      rw [←archCoordinatesA_pair p,←archCoordinatesB_pair p] at ha
      exact ha
  · rintro ⟨⟨p,hp,he⟩,hw⟩
    refine ⟨p,hp,hD p hp,(archSectionWindow_iff_actual σ _ p (hD p hp) t ht g _).mp ?_⟩
    have h := ((tupleWindow_iff_section σ b t ht g y).mp hw).2
    change mixedPair p=tuplePair y at he
    rw [←he] at h
    rw [←archCoordinatesA_pair p,←archCoordinatesB_pair p]
    exact h

theorem actualCut_volume (D : Set (ArchPair K)) (hm : MeasurableSet D)
    (hD : ∀ p∈D,SelmerRank.archRegular p)
    (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) :
    volume (actualCut D σ (labels σ b) t ht g)=
      ((archVectorHaar mixedPlaceVolume 5).restrict (tupleWindow σ (labels σ b) t (translate g)))
        (tuplePair ⁻¹' (mixedPair '' D)) := by
  have hp := (mixedPair_embedding.measurableSet_image' hm).preimage tuplePair_measurable
  have hw := (tuple_map mixedPlaceVolume σ b t ht _ (translate_det g)).1
  rw [actualCut_eq D hD,Measure.restrict_apply hp,←mixedVector_map]
  exact (Measure.map_apply (mixedVector_measurable 5) (hp.inter hw)).symm

theorem actualCut_sum (D : Set (ArchPair K)) (hm : MeasurableSet D)
    (hD : ∀ p∈D,SelmerRank.archRegular p) (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) :
    (∑ σ : ArchSectionLabels K,∑ b : ArchSectionLabels K,
      (archSignStabilizer σ:ℝ≥0∞)⁻¹ * volume (actualCut D σ b t ht g))=
    totalMeasure mixedPlaceVolume t (translate g) (tuplePair ⁻¹' (mixedPair '' D)) := by
  rw [totalMeasure,Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun σ _=>?_
  rw [tupleMeasure,Measure.finsetSum_apply]
  symm
  refine Fintype.sum_of_injective (labels σ) (labels_injective σ) _ _ ?_ ?_
  · intro b hb
    rw [actualCut_empty D σ b hb,measure_empty,mul_zero]
  · intro b
    rw [actualCut_volume D hm hD,Measure.smul_apply,smul_eq_mul]
    rfl

def archStandardMass (K : Type) [Field K] [NumberField K] : ℝ≥0∞ :=
  Measure.map archChart (archWeight (K:=K) mixedPlaceVolume) (quarticArchSmallWindow K)

theorem actualCut_sum_normalized (D : Set (ArchPair K)) (hm : MeasurableSet D)
    (hD : ∀ p∈D,SelmerRank.archRegular p) (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) :
    (archStandardMass K)⁻¹ * (∑ σ : ArchSectionLabels K,∑ b : ArchSectionLabels K,
      (archSignStabilizer σ:ℝ≥0∞)⁻¹ * volume (actualCut D σ b t ht g))=
    ENNReal.ofReal ((1536:ℝ)^(Module.finrank ℚ K)) * volume D := by
  have h := archWindow_pushforward_standard mixedPlaceVolume t ht g (mixedPair '' D)
    (mixedPair_embedding.measurableSet_image' hm)
  have hsub : mixedPair '' D ⊆ regularTuple K := by
    rintro _ ⟨p,hp,rfl⟩
    exact mixedPair_regular (hD p hp)
  rw [windowSum_measure mixedPlaceVolume t ht g,Set.inter_eq_left.mpr hsub,←mixedPair_map] at h
  have h' := congrArg (fun ν : Measure (ArchVector K 2)=>ν Set.univ) h
  have hD' := mixedPair_embedding.measurableSet_image' hm
  simp only [Measure.smul_apply,smul_eq_mul,Measure.map_apply tuplePair_measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    Measure.map_apply mixedPair_measurable hD',
    Set.preimage_image_eq _ mixedPair_embedding.injective] at h'
  rw [actualCut_sum D hm hD]
  exact h'

theorem archStandardMass_spec :
    ∃ C : ℝ≥0∞, C≠0 ∧ C≠⊤ ∧
      Measure.map archChart (archWeight (K:=K) mixedPlaceVolume)=C • quarticArchHaarMeasure K ∧
      archStandardMass K=C * quarticArchHaarMeasure K (quarticArchSmallWindow K) ∧
      archStandardMass K≠0 ∧ archStandardMass K≠⊤ := by
  obtain ⟨C,h₀,h₁,hC,_⟩ := archFactor_scale (K:=K) mixedPlaceVolume
  obtain ⟨hw,hw'⟩ := quarticArchSmallWindow_haar (K:=K)
  refine ⟨C,h₀,h₁,hC,?_⟩
  rw [archStandardMass,hC,Measure.smul_apply,smul_eq_mul]
  exact ⟨rfl,mul_ne_zero h₀ hw,ENNReal.mul_ne_top h₁ hw'⟩

variable {P D : Type}

def shellBase (Ω : (P × ArchPair K) × D → Prop) (a : IntegralContent K)
    (Z : ℝ) (t : P) : Set (ArchPair K) :=
  {p | quarticShellSlice a Z p ∧ ∃ d,Ω ((t,p),d)}

theorem shellWindow_actualCut (Ω : (P × ArchPair K) × D → Prop) (σ b : ArchSectionLabels K)
    (a : IntegralContent K) (Z : ℝ) (hZ : 0<Z) (g : QuarticArchGroup K) (t : P) :
    quarticShellWindow Ω σ b a Z hZ g t=
      actualCut (shellBase Ω a Z t) σ b (archQuarticScale K Z) (archQuarticScale_pos K hZ) g := by
  ext y
  exact ⟨fun ⟨p,hp,hd,h⟩=>⟨p,⟨hp,hd⟩,hp.1.1,h⟩,fun ⟨p,⟨hp,hd⟩,_,h⟩=>⟨p,hp,hd,h⟩⟩

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {Ω : (P × ArchPair K) × D → Prop}

theorem shellBase_measurable (hΩ : RealExpRegion _ Ω)
    (a : IntegralContent K) (Z : ℝ) (t : P) : MeasurableSet (shellBase Ω a Z t) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : BorelSpace (ArchPair K) := inferInstance
  have h := RealExpRegion.sigmaMeasurable (RealExpRegion.sigmaPreimage
    (f:=fun p : ArchPair K=>(t,p)) (by fun_prop) hΩ.sigmaCompact_projection)
  exact (archDomain_measurable.inter
    ((measurableSet_le measurable_const archPairHeight_continuous.measurable).inter
     (measurableSet_lt archPairHeight_continuous.measurable measurable_const))).inter h

theorem shellWindow_sum (hΩ : RealExpRegion _ Ω)
    (a : IntegralContent K) (Z : ℝ) (hZ : 0<Z) (g : QuarticArchGroup K) (t : P) :
    (∑ σ : ArchSectionLabels K,∑ b : ArchSectionLabels K,
      (archSignStabilizer σ:ℝ≥0∞)⁻¹ * volume (quarticShellWindow Ω σ b a Z hZ g t))=
    archStandardMass K * (ENNReal.ofReal ((1536:ℝ)^(Module.finrank ℚ K)) *
      volume (shellBase Ω a Z t)) := by
  obtain ⟨_,_,_,_,_,h₀,h₁⟩ := archStandardMass_spec (K:=K)
  have h := actualCut_sum_normalized _ (shellBase_measurable hΩ a Z t)
    (fun _ hp=>hp.1.1.1) _ (archQuarticScale_pos K hZ) g
  simp_rw [shellWindow_actualCut]
  rw [←h,←mul_assoc,ENNReal.mul_inv_cancel h₀ h₁,one_mul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] in
theorem shellWindow_weight_ne_top (Ω : (P × ArchPair K) × D → Prop) (σ b : ArchSectionLabels K)
    (a : IntegralContent K) (Z : ℝ) (hZ : 0<Z) (g : QuarticArchGroup K) (t : P) :
    (archSignStabilizer σ:ℝ≥0∞)⁻¹ * volume (quarticShellWindow Ω σ b a Z hZ g t) ≠ ⊤ := by
  have hσ : archSignStabilizer σ ≠ 0 := by
    unfold archSignStabilizer
    exact Finset.prod_ne_zero_iff.mpr fun _ _=>by split <;> decide
  have h := quarticShellWindow_bounded Ω σ b a Z hZ g t
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : BorelSpace (mixedSpace K) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin 5→mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 5=>(volume : Measure (mixedSpace K)))
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hσ))
    h.measure_lt_top.ne

theorem shellBase_volume_ne_top (hΩ : RealExpRegion _ Ω)
    (a : IntegralContent K) (Z : ℝ) (hZ : 0<Z) (t : P) :
    volume (shellBase Ω a Z t) ≠ ⊤ := by
  obtain ⟨_,_,_,_,_,h₀,_⟩ := archStandardMass_spec (K:=K)
  have h := shellWindow_sum hΩ a Z hZ 1 t
  have hh := ENNReal.sum_ne_top.mpr (fun σ (_ : σ∈Finset.univ)=>
    ENNReal.sum_ne_top.mpr (fun b (_ : b∈Finset.univ)=>shellWindow_weight_ne_top Ω σ b a Z hZ 1 t))
  rw [h] at hh
  intro he
  rw [he,ENNReal.mul_top (by positivity),ENNReal.mul_top h₀] at hh
  exact hh rfl

/-- In the real-valued normalization used in the lattice discrepancy, all section labels
are summed, with the disallowed ones contributing zero. -/
theorem shellWindow_sum_real (hΩ : RealExpRegion _ Ω)
    (a : IntegralContent K) (Z : ℝ) (hZ : 0<Z) (g : QuarticArchGroup K) (t : P) :
    (∑ σ : ArchSectionLabels K,∑ b : ArchSectionLabels K,
      (archSignStabilizer σ:ℝ)⁻¹ * volume.real (quarticShellWindow Ω σ b a Z hZ g t))=
    (archStandardMass K).toReal * ((1536:ℝ)^(Module.finrank ℚ K) *
      volume.real (shellBase Ω a Z t)) := by
  have h := congrArg ENNReal.toReal (shellWindow_sum hΩ a Z hZ g t)
  have hf (σ : ArchSectionLabels K) (b : ArchSectionLabels K) (_ : b∈Finset.univ) :=
    shellWindow_weight_ne_top Ω σ b a Z hZ g t
  rw [ENNReal.toReal_sum (fun σ _=>ENNReal.sum_ne_top.mpr (hf σ))] at h
  simp_rw [fun σ=>ENNReal.toReal_sum (hf σ),ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_ofReal (show 0≤(1536:ℝ)^(Module.finrank ℚ K) by positivity)] at h
  exact h

/- With a prescribed archimedean group Haar measure, a single conversion factor works
for every translated shell and every admissible auxiliary family. -/
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] in
theorem shellWindow_haar_normalized :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧
      Measure.map archChart (archWeight (K:=K) mixedPlaceVolume)=C • quarticArchHaarMeasure K ∧
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {Ω : (E × ArchPair K) × F → Prop},RealExpRegion _ Ω →
        ∀ (a : IntegralContent K) (Z : ℝ) (hZ : 0<Z) (g : QuarticArchGroup K) (t : E),
          ((quarticArchHaarMeasure K).real (quarticArchSmallWindow K))⁻¹ *
            (∑ σ : ArchSectionLabels K,∑ b : ArchSectionLabels K,
              (archSignStabilizer σ:ℝ)⁻¹ * volume.real (quarticShellWindow Ω σ b a Z hZ g t))=
          C.toReal * (1536:ℝ)^(Module.finrank ℚ K) * volume.real (shellBase Ω a Z t) := by
  obtain ⟨C,h₀,h₁,hC,he,_⟩ := archStandardMass_spec (K:=K)
  refine ⟨C,h₀,h₁,hC,?_⟩
  intro E F _ _ _ _ _ _ Ω hΩ a Z hZ g t
  obtain ⟨hw,hw'⟩ := quarticArchSmallWindow_haar (K:=K)
  have hw₀ := (ENNReal.toReal_pos hw hw').ne'
  rw [shellWindow_sum_real hΩ,he,ENNReal.toReal_mul,Measure.real_def]
  field_simp

end SelmerRank.QuarticArchChart
