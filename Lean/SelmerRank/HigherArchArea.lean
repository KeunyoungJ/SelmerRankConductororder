import SelmerRank.HigherWeilFiberVolume

/-! A local upper estimate on measurable cuts gives a global
multiplicity estimate by a countable disjoint partition. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set Topology Filter
open scoped Classical ENNReal NNReal
namespace SelmerRank.HigherSiegel
open HigherWeilFiberVolume
variable {X Y : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]

theorem area_le (μ : Measure X) (ν : Measure Y) (f : X → Y)
    (S : Set X) (hS : MeasurableSet S) (c : ℝ≥0∞)
    (h : ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f (S ∩ U) ∧
      ∀ T ⊆ S ∩ U, MeasurableSet T → ν (f '' T) ≤ c * μ T) :
    (∫⁻ y, count f S y ∂ν) ≤ c * μ S := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp [count]
  have : Nonempty S := hne.to_subtype
  choose U ho hu hi hmeas using fun x : S => h x x.property
  obtain ⟨u,hu'⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover U ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hu ⟨x,h⟩⟩)
  let T := fun i => S ∩ disjointed (U ∘ u) i
  have hT : S = ⋃ i, T i := by
    unfold T
    rw [←Set.inter_iUnion,iUnion_disjointed]
    exact (Set.inter_eq_self_of_subset_left hu').symm
  have hd : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    (disjoint_disjointed _).mono fun _ _ => Disjoint.mono inter_subset_right inter_subset_right
  have hsub (i) : T i ⊆ S ∩ U (u i) := inter_subset_inter Subset.rfl (disjointed_subset _ i)
  have hm (i) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (ho (u j)).measurableSet) i)
  let V := fun i => toMeasurable ν (f '' T i)
  have hv (i) : MeasurableSet (V i) := measurableSet_toMeasurable _ _
  rw [count_partition f S T hT hd (fun i => (hi _).mono (hsub i)), hT,measure_iUnion hd hm,
    ← ENNReal.tsum_mul_left]
  refine (lintegral_mono (g:=fun y => ∑' i, (V i).indicator (fun _ => (1:ℝ≥0∞)) y)
    (fun y => ENNReal.tsum_le_tsum fun i => ?_)).trans ?_
  · by_cases hy : y ∈ f '' T i
    · rw [indicator_of_mem hy,indicator_of_mem (subset_toMeasurable ν _ hy)]
    · rw [indicator_of_notMem hy]
      exact zero_le
  · rw [lintegral_tsum (fun i => (measurable_const.indicator (hv i)).aemeasurable)]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [lintegral_indicator (hv i),lintegral_const,Measure.restrict_apply_univ,one_mul,
      show ν (V i) = ν (f '' T i) from measure_toMeasurable _]
    exact hmeas (u i) (T i) (hsub i) (hm i)


theorem prod_reparam {A B Z : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]
    (θ : Measure A) [SFinite θ] (μ : Measure B) (κ : Measure Z) [SFinite κ]
    (p : A → B) (U : Set A) (V : Set Z) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (c : ℝ≥0∞) (h : (θ.restrict U).map p ≤ c • μ) (hp : Measurable p)
    (T : Set (B × Z)) (hT : MeasurableSet T) :
    (θ.prod κ) ((Prod.map p id ⁻¹' T) ∩ (U ×ˢ V)) ≤ c * (μ.prod κ) T := by
  have he := Measure.prod_mono h (show κ.restrict V ≤ κ from Measure.restrict_le_self)
  rw [Measure.prod_smul_left] at he
  have hm : Measurable (Prod.map p (id : Z → Z)) := hp.prodMap measurable_id
  rw [← Measure.restrict_apply' (hU.prod hV),← Measure.prod_restrict,
    ← Measure.map_apply hm hT,
    ← Measure.map_prod_map_of_aemeasurable _ _ hp.aemeasurable aemeasurable_id,Measure.map_id]
  exact he T

theorem reparam_image {A B Z : Type} (p : A → B) (U : Set A) (V : Set Z)
    (T : Set (B × Z)) (hT : T ⊆ (p '' U) ×ˢ V) :
    Prod.map p id '' ((Prod.map p id ⁻¹' T) ∩ (U ×ˢ V)) = T := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,_⟩,rfl⟩
    exact hx
  · intro hz
    obtain ⟨⟨a,ha,he⟩,hv⟩ := hT hz
    exact ⟨(a,z.2),⟨by rw [mem_preimage]; exact (show Prod.map p id (a,z.2) = z from Prod.ext he rfl) ▸ hz,
      ha,hv⟩,Prod.ext he rfl⟩


theorem chart_image_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → E) (x : E)
    (L : E →L[ℝ] E) (h : HasStrictFDerivAt f L x)
    (m : ℝ≥0) (hm : ENNReal.ofReal |L.det| < m) :
    ∃ U ∈ 𝓝 x, ∀ T ⊆ U, μ (f '' T) ≤ m * μ T := by
  obtain ⟨δ,hδ,hpos⟩ := ((addHaar_image_le_mul_of_det_lt μ L hm).and self_mem_nhdsWithin).exists
  obtain ⟨U,hU,hf⟩ := h.approximates_deriv_on_nhds (Or.inr hpos)
  exact ⟨U,hU,fun T ht => hδ T f (hf.mono_set ht)⟩

theorem chart_image_ge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → E) (x : E)
    (L : E →L[ℝ] E) (h : HasStrictFDerivAt f L x)
    (m : ℝ≥0) (hm : (m:ℝ≥0∞) < ENNReal.ofReal |L.det|) :
    ∃ U ∈ 𝓝 x, ∀ T ⊆ U, (m:ℝ≥0∞) * μ T ≤ μ (f '' T) := by
  obtain ⟨δ,hδ,hpos⟩ := ((mul_le_addHaar_image_of_lt_det μ L hm).and self_mem_nhdsWithin).exists
  obtain ⟨U,hU,hf⟩ := h.approximates_deriv_on_nhds (Or.inr hpos)
  exact ⟨U,hU,fun T ht => hδ T f (hf.mono_set ht)⟩

end SelmerRank.HigherSiegel
