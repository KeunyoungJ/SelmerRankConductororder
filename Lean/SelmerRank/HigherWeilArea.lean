import SelmerRank.HigherWeilFiberVolume

/-! The weighted finite-place change of variables for an arbitrary
nonnegative measurable test function. Multiplicities are measured by
the extended cardinal of the full preimage in the chosen domain. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Topology
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilArea
open HigherWeilPatchVolume HigherWeilFiberVolume

variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K} {n : ℕ}
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {μ : Measure G}
    {f : G × (Fin 2 → LocalField v) → Fin n → LocalField v} {c : LocalField v}
    {S : Set (G × (Fin 2 → LocalField v))}

omit [SecondCountableTopology G] [BorelSpace G] in
theorem continuous (h : ∀ x ∈ S, Around v μ f c x.1 x.2) : ContinuousOn f S := by
  intro p hp
  obtain ⟨B,C,hB,_,hx,hC,_,hy,H⟩ := h p hp
  exact (H.cont.continuousAt ((hB.prod hC).mem_nhds
    (show p ∈ B ×ˢ C from ⟨hx,hy⟩))).continuousWithinAt

theorem pushforward (hS : MeasurableSet S) (h : ∀ x ∈ S, Around v μ f c x.1 x.2) :
    (localFieldVectorHaar v n).withDensity (count f S) = ENNReal.ofReal ‖c‖ •
      Measure.map f ((μ.prod (localFieldVectorHaar v 2)).restrict S) := by
  ext T hT
  have hc := continuous h
  have hpre : MeasurableSet (f ⁻¹' T ∩ S) := by
    have hm := (MeasurableEmbedding.subtype_coe hS).measurableSet_image'
      (hT.preimage (continuousOn_iff_continuous_domRestrict.mp hc).measurable)
    change MeasurableSet ((Subtype.val : S → _) '' (Subtype.val ⁻¹' (f ⁻¹' T))) at hm
    rw [Set.image_preimage_eq_inter_range,Subtype.range_val] at hm
    exact hm
  have he : T.indicator (count f S) = count f (f ⁻¹' T ∩ S) := by
    funext y
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy]
      have ha : {x ∈ f ⁻¹' T ∩ S | f x = y} = {x ∈ S | f x = y} := by
        ext x
        exact ⟨fun e => ⟨e.1.2,e.2⟩,fun e => ⟨⟨show f x ∈ T from e.2.symm ▸ hy,e.1⟩,e.2⟩⟩
      unfold HigherWeilFiberVolume.count
      rw [ha]
    · have ha : {x ∈ f ⁻¹' T ∩ S | f x = y} = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun x e => hy (e.2 ▸ (show f x ∈ T from e.1.1)))
      rw [Set.indicator_of_notMem hy,HigherWeilFiberVolume.count,ha]
      simp
  rw [withDensity_apply _ hT,←lintegral_indicator hT,he,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply_of_aemeasurable (hc.aemeasurable hS) hT,Measure.restrict_apply' hS]
  exact (area hpre (fun x hx => h x hx.2)).2.2

theorem weighted (hS : MeasurableSet S) (h : ∀ x ∈ S, Around v μ f c x.1 x.2)
    {φ : (Fin n → LocalField v) → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ y, count f S y * φ y ∂localFieldVectorHaar v n) =
      ENNReal.ofReal ‖c‖ * ∫⁻ p in S, φ (f p) ∂μ.prod (localFieldVectorHaar v 2) := by
  have hm := (area hS h).1
  have hc := continuous h
  change (∫⁻ y, (count f S * φ) y ∂localFieldVectorHaar v n) = _
  rw [←lintegral_withDensity_eq_lintegral_mul _ hm hφ,pushforward hS h,
    lintegral_smul_measure,smul_eq_mul,lintegral_map' hφ.aemeasurable (hc.aemeasurable hS)]

theorem rectangle [SFinite μ] {B : Set G} {T : Set (Fin 2 → LocalField v)}
    (hB : MeasurableSet B) (hT : MeasurableSet T)
    (h : ∀ x ∈ B ×ˢ T, Around v μ f c x.1 x.2)
    {φ : (Fin n → LocalField v) → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ y in f '' (B ×ˢ T), count f (B ×ˢ T) y * φ y ∂localFieldVectorHaar v n) =
      ENNReal.ofReal ‖c‖ * ∫⁻ z in T, ∫⁻ g in B, φ (f (g,z)) ∂μ ∂localFieldVectorHaar v 2 := by
  have hS := hB.prod hT
  have hm := (area hS h).2.1
  have hh : (f '' (B ×ˢ T)).indicator (fun y => count f (B ×ˢ T) y * φ y) =
      fun y => count f (B ×ˢ T) y * φ y := by
    funext y
    by_cases hy : y ∈ f '' (B ×ˢ T)
    · exact Set.indicator_of_mem hy _
    · have ha : {x ∈ B ×ˢ T | f x = y} = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun x e => hy ⟨x,e.1,e.2⟩)
      rw [Set.indicator_of_notMem hy,HigherWeilFiberVolume.count,ha]
      simp
  rw [←lintegral_indicator hm,hh,weighted hS h hφ,setLIntegral_prod_symm (fun p => φ (f p))
    (hφ.comp_aemeasurable ((continuous h).aemeasurable hS))]

theorem image_le (hS : MeasurableSet S) (h : ∀ x ∈ S, Around v μ f c x.1 x.2) :
    localFieldVectorHaar v n (f '' S) ≤ ENNReal.ofReal ‖c‖ *
      (μ.prod (localFieldVectorHaar v 2)) S := by
  obtain ⟨T,hT,hd,hp⟩ := OnBox.partition hS h
  rw [hT,Set.image_iUnion,measure_iUnion hd (fun i => (hp i).1),←ENNReal.tsum_mul_left]
  exact (measure_iUnion_le _).trans_eq (tsum_congr (fun i => (hp i).2.2.2))

end SelmerRank.HigherWeilArea
