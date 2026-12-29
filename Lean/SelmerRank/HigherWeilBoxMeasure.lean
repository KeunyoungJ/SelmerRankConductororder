import SelmerRank.HigherWeilPatchVolume

/-! From images of rectangles to arbitrary cuts of an injective chart.
The extension uses finite measures on the compact box. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Topology
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilPatchVolume.OnBox
variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K} {n : ℕ}
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G}
    {f : G × (Fin 2 → LocalField v) → Fin n → LocalField v} {c : LocalField v}
    {B : Set G} {C : Set (Fin 2 → LocalField v)}

omit [BorelSpace G] in
theorem openEmbedding (H : OnBox v μ f c B C) (ho : IsOpen B) (hp : IsOpen C) :
    IsOpenEmbedding ((B ×ˢ C).domRestrict f) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp H.cont)
    (fun x y h => Subtype.ext (H.inj x.property y.property h)) ?_
  intro S hS
  change IsOpen ((f ∘ Subtype.val) '' S)
  rw [Set.image_comp]
  exact H.opened _ ((Set.image_subset_range _ _).trans (by rw [Subtype.range_val]))
    ((ho.prod hp).isOpenEmbedding_subtypeVal.isOpenMap _ hS)

theorem cuts (H : OnBox v μ f c B C) (ho : IsOpen B) (hb : IsCompact B)
    (hp : IsOpen C) (hc : IsCompact C) (S : Set (G × (Fin 2 → LocalField v))) :
    localFieldVectorHaar v n (f '' (S ∩ (B ×ˢ C))) = ENNReal.ofReal ‖c‖ *
      (μ.prod (localFieldVectorHaar v 2)) (S ∩ (B ×ˢ C)) := by
  let D := B ×ˢ C
  let ν := localFieldVectorHaar v n
  let ρ := μ.prod (localFieldVectorHaar v 2)
  let ξ := Measure.map (Subtype.val : D → _) (ν.comap (D.domRestrict f))
  have hν := (H.openEmbedding ho hp).measurableEmbedding
  have hv := MeasurableEmbedding.subtype_coe (ho.prod hp).measurableSet
  have he (T : Set (G × (Fin 2 → LocalField v))) : ξ T = ν (f '' (T ∩ D)) := by
    unfold ξ
    rw [hv.map_apply,hν.comap_apply]
    change ν ((f ∘ Subtype.val) '' ((Subtype.val : D → _) ⁻¹' T)) = _
    rw [Set.image_comp,Set.image_preimage_eq_inter_range,Subtype.range_val]
  have : IsFiniteMeasure ξ := by
    refine ⟨?_⟩
    rw [he,univ_inter]
    exact ((hb.prod hc).image_of_continuousOn H.cont).measure_lt_top
  have hm : ξ = ENNReal.ofReal ‖c‖ • ρ.restrict D := by
    apply Measure.ext_prod
    intro s t _ _
    rw [he,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' (ho.prod hp).measurableSet]
    unfold D ρ ν
    rw [Set.prod_inter_prod,Measure.prod_prod,H.mass _ inter_subset_right _ inter_subset_right]
  rw [←he S,hm,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' (ho.prod hp).measurableSet]

theorem measurable_image (H : OnBox v μ f c B C) (ho : IsOpen B) (hp : IsOpen C)
    {S : Set (G × (Fin 2 → LocalField v))} (hs : S ⊆ B ×ˢ C) (hS : MeasurableSet S) :
    MeasurableSet (f '' S) := by
  have h := (H.openEmbedding ho hp).measurableEmbedding.measurableSet_image'
    (hS.preimage measurable_subtype_coe)
  change MeasurableSet ((f ∘ Subtype.val) '' ((Subtype.val : (B ×ˢ C) → _) ⁻¹' S)) at h
  rw [Set.image_comp,Set.image_preimage_eq_inter_range,Subtype.range_val,
    Set.inter_eq_self_of_subset_left hs] at h
  exact h

theorem image_measure (H : OnBox v μ f c B C) (ho : IsOpen B) (hb : IsCompact B)
    (hp : IsOpen C) (hc : IsCompact C) :
    (localFieldVectorHaar v n).restrict (f '' (B ×ˢ C)) =
      ENNReal.ofReal ‖c‖ • Measure.map f
        ((μ.prod (localFieldVectorHaar v 2)).restrict (B ×ˢ C)) := by
  ext T hT
  rw [Measure.restrict_apply hT,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply_of_aemeasurable (H.cont.aemeasurable (ho.prod hp).measurableSet) hT,
    Measure.restrict_apply' (ho.prod hp).measurableSet,←H.cuts ho hb hp hc,
    Set.inter_comm (f ⁻¹' T),Set.image_inter_preimage,Set.inter_comm]

section Gluing
variable [SecondCountableTopology G]

theorem partition {S : Set (G × (Fin 2 → LocalField v))} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, Around v μ f c x.1 x.2) :
    ∃ T : ℕ → Set (G × (Fin 2 → LocalField v)), S = ⋃ i, T i ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧ ∀ i, MeasurableSet (T i) ∧ MeasurableSet (f '' T i) ∧
        InjOn f (T i) ∧ localFieldVectorHaar v n (f '' T i) = ENNReal.ofReal ‖c‖ *
          (μ.prod (localFieldVectorHaar v 2)) (T i) := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · refine ⟨fun _ => ∅,by simp,fun _ _ _ => by simp,?_⟩
    simp
  have : Nonempty S := hne.to_subtype
  choose A D ha hac hx hd hdc hy hb using fun x : S => h x x.property
  let U := fun x : S => A x ×ˢ D x
  have ho (x : S) : IsOpen (U x) := (ha x).prod (hd x)
  obtain ⟨u,hu⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover U ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩,hy ⟨x,h⟩⟩)
  let T := fun i => S ∩ disjointed (U ∘ u) i
  refine ⟨T,?_,(disjoint_disjointed _).mono fun _ _ => Disjoint.mono inter_subset_right
    inter_subset_right,?_⟩
  · unfold T
    rw [←Set.inter_iUnion,iUnion_disjointed]
    exact (Set.inter_eq_self_of_subset_left hu).symm
  · intro i
    have hT : MeasurableSet (T i) := hS.inter
      (MeasurableSet.disjointed (fun i => (ho (u i)).measurableSet) i)
    have ht : T i ⊆ U (u i) := inter_subset_right.trans (disjointed_subset _ i)
    refine ⟨hT,(hb (u i)).measurable_image (ha _) (hd _) ht hT,(hb _).inj.mono ht,?_⟩
    have ht' := (hb (u i)).cuts (ha _) (hac _) (hd _) (hdc _) (T i)
    rwa [Set.inter_eq_self_of_subset_left ht] at ht'

theorem borel_volume {S : Set (G × (Fin 2 → LocalField v))} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, Around v μ f c x.1 x.2) (hi : InjOn f S) :
    MeasurableSet (f '' S) ∧ localFieldVectorHaar v n (f '' S) = ENNReal.ofReal ‖c‖ *
      (μ.prod (localFieldVectorHaar v 2)) S := by
  obtain ⟨T,hT,hd,hp⟩ := partition hS h
  have ht (i : ℕ) : T i ⊆ S := hT.symm ▸ subset_iUnion T i
  have hd' : Pairwise (fun i j => Disjoint (f '' T i) (f '' T j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
    exact Set.disjoint_left.mp (hd hij) hx (hi (ht j hy) (ht i hx) hxy ▸ hy)
  rw [hT,Set.image_iUnion]
  refine ⟨MeasurableSet.iUnion (fun i => (hp i).2.1),?_⟩
  rw [measure_iUnion hd' (fun i => (hp i).2.1),measure_iUnion hd (fun i => (hp i).1),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr (fun i => (hp i).2.2.2)

end Gluing
end SelmerRank.HigherWeilPatchVolume.OnBox
