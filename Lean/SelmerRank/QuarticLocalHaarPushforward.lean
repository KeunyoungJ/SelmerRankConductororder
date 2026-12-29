import SelmerRank.QuarticLocalHaarPatch
import SelmerRank.LocalFiberMass
import Mathlib.Topology.Bases

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
open MeasureTheory Set Filter SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank


section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem map_withDensity_restrict_eq (μ : Measure X) (π : X→Y) (hπ : Measurable π)
    (w : X→ℝ≥0∞) {B : Set Y} (hB : MeasurableSet B) :
    (Measure.map π (μ.withDensity w)).restrict B =
      Measure.map π ((μ.restrict (π ⁻¹' B)).withDensity w) := by
  rw [Measure.restrict_map hπ hB,restrict_withDensity (hB.preimage hπ)]

theorem map_withDensity_eq_restrict_of_zero_outside (μ : Measure X)
    (π : X→Y) (hπ : Measurable π) (w : X→ℝ≥0∞) {B : Set Y} (hB : MeasurableSet B)
    (hz : ∀ x,π x∉B→w x=0) :
    Measure.map π (μ.withDensity w)=(Measure.map π (μ.withDensity w)).restrict B := by
  have he : (π ⁻¹' B).indicator w=w := by
    funext x
    by_cases hx : x∈π ⁻¹' B
    · exact Set.indicator_of_mem hx w
    · exact (Set.indicator_of_notMem hx w).trans (hz x hx).symm
  rw [map_withDensity_restrict_eq μ π hπ w hB,←withDensity_indicator (hB.preimage hπ),he]

variable [TopologicalSpace Y] [SecondCountableTopology Y]

theorem restrict_eq_of_open_patches (μ ν : Measure Y) (B : Set Y)
    (h : ∀ p∈B,∃ V : Set Y,IsOpen V ∧ p∈V ∧ V⊆B ∧ μ.restrict V=ν.restrict V) :
    μ.restrict B=ν.restrict B := by
  choose V hVo hVp hVB he using fun p : B=>h p p.property
  obtain ⟨T,hTc,hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hcover : ⋃ p∈T,V p=B := hTU.trans <|
    Set.Subset.antisymm (Set.iUnion_subset hVB) (fun p hp=>Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hVp _⟩)
  rw [←hcover,Measure.restrict_biUnion_congr hTc]
  exact fun p _=>he p

variable [OpensMeasurableSpace Y]

theorem map_withDensity_restrict_eq_of_open_patches (μ : Measure X) (ν : Measure Y)
    (π : X→Y) (hπ : Measurable π) (w : X→ℝ≥0∞) (B : Set Y) (C : ℝ≥0∞)
    (h : ∀ p∈B,∃ V : Set Y,IsOpen V ∧ p∈V ∧ V⊆B ∧
      Measure.map π ((μ.restrict (π ⁻¹' V)).withDensity w)=C • ν.restrict V) :
    (Measure.map π (μ.withDensity w)).restrict B=C • ν.restrict B := by
  rw [←Measure.restrict_smul]
  apply restrict_eq_of_open_patches
  intro p hp
  obtain ⟨V,hVo,hVp,hVB,he⟩ := h p hp
  refine ⟨V,hVo,hVp,hVB,?_⟩
  rw [map_withDensity_restrict_eq μ π hπ w hVo.measurableSet,Measure.restrict_smul,he]

theorem map_withDensity_eq_of_open_patches (μ : Measure X) (ν : Measure Y)
    (π : X→Y) (hπ : Measurable π) (w : X→ℝ≥0∞) {B : Set Y} (hB : IsOpen B) (C : ℝ≥0∞)
    (hz : ∀ x,π x∉B→w x=0)
    (h : ∀ p∈B,∃ V : Set Y,IsOpen V ∧ p∈V ∧ V⊆B ∧
      Measure.map π ((μ.restrict (π ⁻¹' V)).withDensity w)=C • ν.restrict V) :
    Measure.map π (μ.withDensity w)=C • ν.restrict B :=
  (map_withDensity_eq_restrict_of_zero_outside μ π hπ w hB.measurableSet hz).trans
    (map_withDensity_restrict_eq_of_open_patches μ ν π hπ w B C h)

end
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem HomogeneousDiscriminant.local_eval_ne_zero_ae {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (hn : 0<n) (he : 0<e) :
    ∀ᵐ x ∂localVectorHaar v (n+1),D.eval x≠0 := by
  have hp := measurePreserving_eval_infinitePi (fun u : FinitePrime K=>localVectorHaar u (n+1)) v
  have hS : IsOpen {x : Fin (n+1)→LocalIntegers v | D.eval x≠0} :=
    isClosed_singleton.isOpen_compl.preimage (MvPolynomial.continuous_eval _)
  rw [←hp.map_eq,ae_map_iff hp.measurable.aemeasurable hS.measurableSet]
  exact (D.record_ae (K:=K) hn he).mono (fun _ hx=>hx.1 v)

theorem quarticMeasurablePlaceWeight_ae (A : IntegralContent K) :
    quarticMeasurablePlaceWeight v A=ᵐ[localVectorHaar v 5] quarticVectorPlaceWeight v A := by
  filter_upwards [HomogeneousDiscriminant.local_eval_ne_zero_ae v quarticDeltaStarData
    (by decide) (by decide)] with x hx
  exact ite_eq_left hx

theorem quarticMeasurablePlaceWeight_withDensity_eq (A : IntegralContent K) :
    (localVectorHaar v 5).withDensity (fun x=>ENNReal.ofReal (quarticMeasurablePlaceWeight v A x))=
    (localVectorHaar v 5).withDensity (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x)) :=
  withDensity_congr_ae ((quarticMeasurablePlaceWeight_ae v A).mono
    (fun _ hx=>congrArg ENNReal.ofReal hx))

theorem quarticMeasurablePlaceWeight_zero_of_notMem_base (A : IntegralContent K)
    (c : ℕ) (hc : (c:ℤ)=contentAt A v) (x : Fin 5→LocalIntegers v)
    (hx : quarticLocalVectorPair v x∉quarticLocalInvariantBase v c) :
    quarticMeasurablePlaceWeight v A x=0 := by
  unfold quarticMeasurablePlaceWeight
  split
  next hd =>
    change quarticPlaceWeight v (contentAt A v) (quarticLocalVectorModel v x)=0
    rw [←hc,quarticPlaceWeight,ite_eq_right]
    intro h
    exact hx ((quarticNormalizedPair_mem_base v c _).mpr
      ⟨(quarticLocalVector_deltaStar_ne_zero v x).mp hd,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  next => rfl

theorem quarticMeasurablePlaceWeight_eq_of_mem_base (A : IntegralContent K)
    (c : ℕ) (x : Fin 5→LocalIntegers v)
    (hx : quarticLocalVectorPair v x∈quarticLocalInvariantBase v c) :
    quarticMeasurablePlaceWeight v A x=quarticVectorPlaceWeight v A x :=
  ite_eq_left ((quarticLocalVector_deltaStar_ne_zero v x).mpr
    ((quarticNormalizedPair_mem_base v c _).mp hx).1)

theorem quarticMeasurablePlaceWeight_map_restrict (A : IntegralContent K)
    (c : ℕ) (hc : (c:ℤ)=contentAt A v) :
    Measure.map (quarticLocalVectorPair v) ((localVectorHaar v 5).withDensity
      (fun x=>ENNReal.ofReal (quarticMeasurablePlaceWeight v A x))) =
    (Measure.map (quarticLocalVectorPair v) ((localVectorHaar v 5).withDensity
      (fun x=>ENNReal.ofReal (quarticMeasurablePlaceWeight v A x)))).restrict
        (quarticLocalInvariantBase v c) := by
  apply map_withDensity_eq_restrict_of_zero_outside _ _
    (quarticLocalVectorPair_continuous v).measurable _ (quarticLocalInvariantBase_isOpen v c).measurableSet
  intro x hx
  rw [quarticMeasurablePlaceWeight_zero_of_notMem_base v A c hc x hx,ENNReal.ofReal_zero]

theorem quarticMeasurablePlaceWeight_map_of_patches (A : IntegralContent K)
    (c : ℕ) (hc : (c:ℤ)=contentAt A v) (C : ℝ≥0∞)
    (h : ∀ p∈quarticLocalInvariantBase v c,∃ V : Set (Fin 2→LocalField v),
      IsOpen V ∧ p∈V ∧ V⊆quarticLocalInvariantBase v c ∧
      Measure.map (quarticLocalVectorPair v)
        (((localVectorHaar v 5).restrict (quarticLocalVectorPair v ⁻¹' V)).withDensity
          (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x)))=
        C • (localFieldVectorHaar v 2).restrict V) :
    Measure.map (quarticLocalVectorPair v) ((localVectorHaar v 5).withDensity
      (fun x=>ENNReal.ofReal (quarticMeasurablePlaceWeight v A x)))=
        C • (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v c) := by
  rw [quarticMeasurablePlaceWeight_map_restrict v A c hc]
  rw [quarticMeasurablePlaceWeight_withDensity_eq]
  exact map_withDensity_restrict_eq_of_open_patches _ _ _
    (quarticLocalVectorPair_continuous v).measurable _ _ _ h

theorem quarticLocalHaar_pushforward (A : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) :
    Measure.map (quarticLocalVectorPair v) ((localVectorHaar v 5).withDensity
      (fun x=>ENNReal.ofReal (quarticMeasurablePlaceWeight v A x)))=
        ENNReal.ofReal (quarticLocalPushforwardFactor v) •
          (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v (contentAt A v).toNat) := by
  have hc := Int.toNat_of_nonneg (contentAt_nonneg A v)
  apply quarticMeasurablePlaceWeight_map_of_patches v A _ hc
  intro p hp
  obtain ⟨V,hVo,_,hVp,hVB,he⟩ := quarticLocalHaar_patch v A hI hM p _ hc hp
  exact ⟨V,hVo,hVp,hVB,he V Subset.rfl hVo.measurableSet⟩

theorem quarticLocalHaar_pushforward_raw (A : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) :
    Measure.map (quarticLocalVectorPair v) ((localVectorHaar v 5).withDensity
      (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x)))=
        ENNReal.ofReal (quarticLocalPushforwardFactor v) •
          (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v (contentAt A v).toNat) := by
  rw [←quarticMeasurablePlaceWeight_withDensity_eq,quarticLocalHaar_pushforward v A hI hM]

theorem quarticLocalHaar_pushforward_cut (A : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    {D : Set (Fin 2→LocalField v)} (hD : MeasurableSet D) :
    Measure.map (quarticLocalVectorPair v)
      (((localVectorHaar v 5).restrict (quarticLocalVectorPair v ⁻¹' D)).withDensity
        (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x))) =
      ENNReal.ofReal (quarticLocalPushforwardFactor v) •
        (localFieldVectorHaar v 2).restrict (D ∩ quarticLocalInvariantBase v (contentAt A v).toNat) := by
  rw [←map_withDensity_restrict_eq _ _ (quarticLocalVectorPair_continuous v).measurable _ hD,
    quarticLocalHaar_pushforward_raw v A hI hM,Measure.restrict_smul,Measure.restrict_restrict hD]

theorem quarticIntegralPairCast_continuous : Continuous (quarticIntegralPairCast v) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

theorem quarticIntegralPairCast_map_base (c : ℕ) :
    Measure.map (quarticIntegralPairCast v)
      ((localPairHaar v).restrict (quarticIntegralPairCast v ⁻¹' quarticLocalInvariantBase v c)) =
    (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v c) := by
  ext D hD
  have hπ := (quarticIntegralPairCast_continuous v).measurable
  rw [Measure.map_apply hπ hD,Measure.restrict_apply (hD.preimage hπ),←Set.preimage_inter,
    Measure.restrict_apply hD]
  apply quarticIntegralPairCast_mass v
    (hD.inter (quarticLocalInvariantBase_isOpen v c).measurableSet)
  intro p hp j
  have hi := quarticLocalPairDepth_integral v hp.2.1.1
  fin_cases j
  · exact hi.1
  · exact hi.2

def quarticIntegralPairDepth (c : ℕ) : Set (LocalIntegers v × LocalIntegers v) :=
  (localResidueIdeal v (4*c) : Set (LocalIntegers v)) ×ˢ
    (localResidueIdeal v (6*c) : Set (LocalIntegers v))

theorem quarticIntegralPairCast_preimage_base (c : ℕ) :
    quarticIntegralPairCast v ⁻¹' quarticLocalInvariantBase v c=
      (quarticIntegralPairDepth v c \ quarticIntegralPairDepth v (c+1)) \
        {p | localForm v p=0} := by
  have h (p : LocalIntegers v × LocalIntegers v) :
      quarticLocalPairDiscriminant v (quarticIntegralPairCast v p)=
      (localForm v p : LocalField v) := by
    change 4*(p.1:LocalField v)^3+27*(p.2:LocalField v)^2 =
      (LocalIntegers v).subtype (4*p.1^3+27*p.2^2)
    simp only [map_add,map_mul,map_pow,map_ofNat]
    rfl
  ext p
  change (_ ∧ quarticLocalPairDiscriminant v (quarticIntegralPairCast v p)≠0)↔
    (_ ∧ localForm v p≠0)
  rw [h]
  apply and_congr_right
  intro _
  apply not_congr
  exact ⟨fun h=>Subtype.ext h,fun h=>by rw [h,ZeroMemClass.coe_zero]⟩

theorem quarticIntegralPairCast_map_depth (c : ℕ) :
    Measure.map (quarticIntegralPairCast v) ((localPairHaar v).restrict
      (quarticIntegralPairDepth v c \ quarticIntegralPairDepth v (c+1)))=
    (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v c) := by
  rw [←quarticIntegralPairCast_map_base,quarticIntegralPairCast_preimage_base]
  congr 1
  apply Measure.restrict_congr_set
  have hn : ∀ᵐ p ∂localPairHaar v,localForm v p≠0 := by
    rw [ae_iff]
    simpa only [not_not] using localForm_zero_null v
  filter_upwards [hn] with p hp
  exact propext (and_iff_left hp).symm

theorem quarticLocalInvariantBase_mass (c : ℕ) :
    (localFieldVectorHaar v 2).real (quarticLocalInvariantBase v c)=
      1/primeNorm v^(10*c) * (1-1/primeNorm v^10) := by
  have hsub : quarticIntegralPairDepth v (c+1) ⊆ quarticIntegralPairDepth v c :=
    fun _ h=>⟨le_trans h.1 (residueThreshold_antitone (by omega)),
      le_trans h.2 (residueThreshold_antitone (by omega))⟩
  have hm : MeasurableSet (quarticIntegralPairDepth v (c+1)) :=
    (localResidueIdeal_open v _).measurableSet.prod (localResidueIdeal_open v _).measurableSet
  have he (j : ℕ) : (localPairHaar v).real (quarticIntegralPairDepth v j)=
      1/primeNorm v^(10*j) := by
    rw [quarticIntegralPairDepth,localRectangle_mass,show 4*j+6*j=10*j by omega]
  have h := congrArg (fun μ : Measure (Fin 2→LocalField v)=>μ Set.univ)
    (quarticIntegralPairCast_map_depth v c)
  rw [Measure.map_apply (quarticIntegralPairCast_continuous v).measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at h
  rw [Measure.real_def,←h,←Measure.real_def,measureReal_sdiff hsub hm (measure_ne_top _ _),
    he,he,mul_add,mul_one,pow_add]
  ring

theorem quarticLocalHaar_integral (A : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) :
    (∫⁻ x,ENNReal.ofReal (quarticMeasurablePlaceWeight v A x) ∂localVectorHaar v 5)=
      ENNReal.ofReal (quarticLocalPushforwardFactor v) *
        ENNReal.ofReal (1/primeNorm v^(10*(contentAt A v).toNat) * (1-1/primeNorm v^10)) := by
  let c := (contentAt A v).toNat
  have ht : localFieldVectorHaar v 2 (quarticLocalInvariantBase v c)≠⊤ := by
    have h := congrArg (fun μ : Measure (Fin 2→LocalField v)=>μ Set.univ)
      (quarticIntegralPairCast_map_base v c)
    rw [Measure.map_apply (quarticIntegralPairCast_continuous v).measurable MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at h
    rw [←h]
    exact measure_ne_top _ _
  have h := congrArg (fun μ : Measure (Fin 2→LocalField v)=>μ Set.univ)
    (quarticLocalHaar_pushforward v A hI hM)
  rw [Measure.map_apply (quarticLocalVectorPair_continuous v).measurable MeasurableSet.univ,
    Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ] at h
  rw [h,←quarticLocalInvariantBase_mass,Measure.real_def,ENNReal.ofReal_toReal ht]

end SelmerRank


