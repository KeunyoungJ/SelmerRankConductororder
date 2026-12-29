import SelmerRank.HigherArchGaugePush

/-! The full matrix chart covers a neighborhood of the identity.
Projection from the determinant kernel therefore gives an open
neighborhood inside the quotient coordinate image. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

theorem quotient_neighborhood {G H X A : Type} [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [One G] [One H] (q : H → G) (hq : IsOpenMap q) (hq₁ : q 1 = 1)
    (j : H → X) (hj : Continuous j) (D : Set X) (hD : D ∈ 𝓝 (j 1))
    (p : A → G) (U : Set A) (h : ∀ z, j z ∈ D → q z ∈ p '' U) :
    p '' U ∈ 𝓝 1 := by
  rw [←hq₁]
  apply hq.nhds_le 1
  change q ⁻¹' (p '' U) ∈ 𝓝 1
  exact mem_of_superset (hj.continuousAt hD) (fun z hz => h z hz)

theorem point_projection_four {F : Type} [Field F] (a b : Fˣ) (t : Fin 18 → F)
    (ht : QuadricIntegralChart.Valid t) (k : QuadricWeilGroup.Kernel F)
    (he : QuadricWeilGroup.split a *
      (QuadricIntegralGroup.correct (QuadricIntegralChart.pair t ht) *
        QuadricIntegralGroup.central b).val = k.val) :
    QuadricWeilGroup.project k = QuadricIntegralChart.point t ht := by
  let y : QuadricWeilGroup.Kernel F := QuadricIntegralGroup.correct (QuadricIntegralChart.pair t ht)
  have h : QuadricWeilGroup.detEquiv F (a,y * QuadricWeilGroup.central b) = QuadricWeilGroup.detEquiv F (1,k) := by
    rw [QuadricWeilGroup.detEquiv_apply,QuadricWeilGroup.detEquiv_apply,map_one,one_mul]
    exact he
  have e := congrArg QuadricWeilGroup.project (congrArg Prod.snd ((QuadricWeilGroup.detEquiv F).injective h))
  rw [map_mul,QuadricWeilGroup.project_central,mul_one] at e
  exact e.symm

theorem point_projection_five {F : Type} [Field F] (a b : Fˣ) (t : Fin 48 → F)
    (ht : PfaffianIntegralChart.Valid t) (k : PfaffianWeilGroup.Kernel F)
    (he : PfaffianWeilGroup.split a *
      (PfaffianIntegralGroup.correct (PfaffianIntegralChart.pair t ht) *
        PfaffianIntegralGroup.central b).val = k.val) :
    PfaffianWeilGroup.project k = PfaffianIntegralChart.point t ht := by
  let y : PfaffianWeilGroup.Kernel F := PfaffianIntegralGroup.correct (PfaffianIntegralChart.pair t ht)
  have h : PfaffianWeilGroup.detEquiv F (a,y * PfaffianWeilGroup.central b) = PfaffianWeilGroup.detEquiv F (1,k) := by
    rw [PfaffianWeilGroup.detEquiv_apply,PfaffianWeilGroup.detEquiv_apply,map_one,one_mul]
    exact he
  have e := congrArg PfaffianWeilGroup.project (congrArg Prod.snd ((PfaffianWeilGroup.detEquiv F).injective h))
  rw [map_mul,PfaffianWeilGroup.project_central,mul_one] at e
  exact e.symm


theorem point_neighborhood_four (P : Set (mixedSpace K)) (U : Set (Space 18 K))
    (hP : ∀ a ∈ P, CubicWeilUnit.Regular (mixedTuple a)) (hU : U ⊆ pointDomain torusFour K)
    (h : (fun x : mixedSpace K × Space 18 K × mixedSpace K => inputRows torusFour x.1 x.2.1 x.2.2) ''
        (P ×ˢ (U ×ˢ P)) ∈ 𝓝 (blockRows torusFour.index (inputChart torusFour (mixedBase K 18)))) :
    pointFour '' U ∈ 𝓝 1 := by
  let H := fun v : InfinitePlace K => QuadricWeilGroup.Kernel v.Completion
  let q := Pi.map (fun v : InfinitePlace K => QuadricWeilGroup.project (F:=v.Completion))
  let j := fun k : ∀ v, H v => (fun v => (k v).val.1.val,fun v => (k v).val.2.val)
  have hq : IsOpenMap q := IsOpenMap.piMap (fun _ => QuotientGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall (fun _ => QuadricWeilGroup.project_surjective))
  have hj : Continuous j := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro v
    · exact Units.continuous_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp (continuous_apply v)))
    · exact Units.continuous_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_apply v)))
  have he : blockRows torusFour.index (inputChart torusFour (mixedBase K 18)) = j 1 := by
    rw [input_base _ (@QuadricIntegralChart.A_zero) (@QuadricIntegralChart.B_zero),blockRows_pack]
    apply Prod.ext <;> funext v i l <;> by_cases h : i = l <;>
      simp [j,Matrix.one_apply,h,mixedTuple,archCompletionOfMixed]
  rw [he,←unit_rows_image torusFour P P U hP hP] at h
  apply quotient_neighborhood q hq (funext fun _ => map_one _) j hj _ h
  rintro k ⟨⟨a,t,b⟩,⟨_,ht,_⟩,hk⟩
  refine ⟨t,ht,?_⟩
  have hv := hU ht
  refine (pointMap_eq torusFour (fun _ u ha hb => QuadricIntegralChart.point u ⟨ha,hb⟩) t hv).trans ?_
  funext v
  have h' := input_rows torusFour (torusValue a) t (torusValue b) v
  rw [torus_value_eval,torus_value_eval] at h'
  have he' := lift_entries_four (a v) (b v) (archEval v ∘ t) (hv v)
  apply Eq.symm
  apply point_projection_four (a v) (b v) (archEval v ∘ t) (hv v) (k v)
  apply Prod.ext <;> apply Units.ext
  · exact he'.1.trans (h'.1.symm.trans (congrFun (congrArg Prod.fst hk) v))
  · exact he'.2.trans (h'.2.symm.trans (congrFun (congrArg Prod.snd hk) v))

theorem point_neighborhood_five (P : Set (mixedSpace K)) (U : Set (Space 48 K))
    (hP : ∀ a ∈ P, CubicWeilUnit.Regular (mixedTuple a)) (hU : U ⊆ pointDomain torusFive K)
    (h : (fun x : mixedSpace K × Space 48 K × mixedSpace K => inputRows torusFive x.1 x.2.1 x.2.2) ''
        (P ×ˢ (U ×ˢ P)) ∈ 𝓝 (blockRows torusFive.index (inputChart torusFive (mixedBase K 48)))) :
    pointFive '' U ∈ 𝓝 1 := by
  let H := fun v : InfinitePlace K => PfaffianWeilGroup.Kernel v.Completion
  let q := Pi.map (fun v : InfinitePlace K => PfaffianWeilGroup.project (F:=v.Completion))
  let j := fun k : ∀ v, H v => (fun v => (k v).val.2.val,fun v => (k v).val.1.val)
  have hq : IsOpenMap q := IsOpenMap.piMap (fun _ => QuotientGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall (fun _ => PfaffianWeilGroup.project_surjective))
  have hj : Continuous j := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro v
    · exact Units.continuous_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_apply v)))
    · exact Units.continuous_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp (continuous_apply v)))
  have he : blockRows torusFive.index (inputChart torusFive (mixedBase K 48)) = j 1 := by
    rw [input_base _ (@PfaffianIntegralChart.A_zero) (@PfaffianIntegralChart.B_zero),blockRows_pack]
    apply Prod.ext <;> funext v i l <;> by_cases h : i = l <;>
      simp [j,Matrix.one_apply,h,mixedTuple,archCompletionOfMixed]
  rw [he,←unit_rows_image torusFive P P U hP hP] at h
  apply quotient_neighborhood q hq (funext fun _ => map_one _) j hj _ h
  rintro k ⟨⟨a,t,b⟩,⟨_,ht,_⟩,hk⟩
  refine ⟨t,ht,?_⟩
  have hv := hU ht
  refine (pointMap_eq torusFive (fun _ u ha hb => PfaffianIntegralChart.point u ⟨ha,hb⟩) t hv).trans ?_
  funext v
  have h' := input_rows torusFive (torusValue a) t (torusValue b) v
  rw [torus_value_eval,torus_value_eval] at h'
  have he' := lift_entries_five (a v) (b v) (archEval v ∘ t) (hv v)
  apply Eq.symm
  apply point_projection_five (a v) (b v) (archEval v ∘ t) (hv v) (k v)
  apply Prod.ext <;> apply Units.ext
  · exact he'.2.trans (h'.2.symm.trans (congrFun (congrArg Prod.snd hk) v))
  · exact he'.1.trans (h'.1.symm.trans (congrFun (congrArg Prod.fst hk) v))


theorem gauge_local_four (η : ℝ≥0) (hη : 1 < η) (U₀ : Set (Space 18 K)) (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : Space 18 K), IsCompact U ∧ U ⊆ U₀ ∩ pointDomain torusFour K ∧
      pointFour '' U ∈ 𝓝 1 ∧
      (volume.restrict U).map pointFour ≤ (η:ℝ≥0∞)^4 • QuadricWeilBeta.gauge K := by
  obtain ⟨P,U,_,hn,_,hc,hu,hr,hpush,h⟩ := gauge_push_four η hη U₀ hU₀
  exact ⟨U,hn,hc,hu,point_neighborhood_four P U hr (hu.trans inter_subset_right) h,hpush⟩
theorem gauge_local_five (η : ℝ≥0) (hη : 1 < η) (U₀ : Set (Space 48 K)) (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : Space 48 K), IsCompact U ∧ U ⊆ U₀ ∩ pointDomain torusFive K ∧
      pointFive '' U ∈ 𝓝 1 ∧
      (volume.restrict U).map pointFive ≤ (η:ℝ≥0∞)^4 • PfaffianWeilBeta.gauge K := by
  obtain ⟨P,U,_,hn,_,hc,hu,hr,hpush,h⟩ := gauge_push_five η hη U₀ hU₀
  exact ⟨U,hn,hc,hu,point_neighborhood_five P U hr (hu.trans inter_subset_right) h,hpush⟩

end SelmerRank.HigherSiegel
