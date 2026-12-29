import SelmerRank.HigherArchAreaLower

/-! Local transfer of the chart estimate to arbitrary measurable cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set Topology Filter
open scoped ENNReal
namespace SelmerRank.HigherSiegel
variable {A G Z X : Type} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Z]
  [MeasurableSpace X] [TopologicalSpace G] [TopologicalSpace Z]

omit [TopologicalSpace G] [TopologicalSpace Z] in
theorem prod_reparam_lower (θ : Measure A) [SFinite θ] (μ : Measure G) [SFinite μ] (κ : Measure Z) [SFinite κ]
    (p : A → G) (U : Set A) (V : Set Z) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (c : ℝ≥0∞) (h : μ.restrict (p '' U) ≤ c • (θ.restrict U).map p) (hp : Measurable p)
    (T : Set (G × Z)) (hT : MeasurableSet T) (hsub : T ⊆ (p '' U) ×ˢ V) :
    (μ.prod κ) T ≤ c * (θ.prod κ) ((Prod.map p id ⁻¹' T) ∩ (U ×ˢ V)) := by
  have he := Measure.prod_mono h (le_refl (κ.restrict V))
  rw [Measure.prod_smul_left] at he
  have hm : Measurable (Prod.map p (id : Z → Z)) := hp.prodMap measurable_id
  rw [←Measure.restrict_apply' (hU.prod hV),←Measure.prod_restrict,
    ←Measure.map_apply hm hT,←Measure.map_prod_map_of_aemeasurable _ _ hp.aemeasurable aemeasurable_id,Measure.map_id]
  have h' := he T
  rw [Measure.prod_restrict,Measure.restrict_apply hT,Set.inter_eq_left.mpr hsub] at h'
  exact h'

theorem local_reparam_lower (θ : Measure A) [SFinite θ] (μ : Measure G) [SFinite μ] (κ : Measure Z) [SFinite κ]
    (ν : Measure X) (f : G × Z → X) (S : Set (G × Z)) (p : A → G)
    (U : Set A) (V : Set Z) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (x : G × Z) (hx : (p '' U) ×ˢ V ∈ 𝓝 x) (hp : Measurable p)
    (c m : ℝ≥0∞) (hpush : μ.restrict (p '' U) ≤ c • (θ.restrict U).map p)
    (hI : InjOn (f ∘ Prod.map p id) (U ×ˢ V))
    (hvol : ∀ T ⊆ U ×ˢ V, m * (θ.prod κ) T ≤ ν ((f ∘ Prod.map p id) '' T)) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ InjOn f (S ∩ O) ∧
      ∀ T ⊆ S ∩ O, MeasurableSet T → m * (μ.prod κ) T ≤ c * ν (f '' T) := by
  obtain ⟨O,hsub,ho,hx⟩ := mem_nhds_iff.mp hx
  refine ⟨O,ho,hx,?_,?_⟩
  · intro y hy z hz he
    obtain ⟨⟨a,ha,ea⟩,hyv⟩ := hsub hy.2
    obtain ⟨⟨b,hb,eb⟩,hzv⟩ := hsub hz.2
    have e := hI (x₁ := (a,y.2)) (x₂ := (b,z.2)) ⟨ha,hyv⟩ ⟨hb,hzv⟩ (by
      simpa [Prod.map,ea,eb] using he)
    exact Prod.ext (ea.symm.trans ((congrArg p (congrArg Prod.fst e)).trans eb))
      (congrArg (Prod.snd : A × Z → Z) e)
  · intro T hT hm
    let R := (Prod.map p id ⁻¹' T) ∩ (U ×ˢ V)
    have he := reparam_image p U V T (hT.trans (inter_subset_right.trans hsub))
    have hv := hvol R inter_subset_right
    rw [Set.image_comp,he] at hv
    have h := prod_reparam_lower θ μ κ p U V hU hV c hpush hp T hm
      (hT.trans (inter_subset_right.trans hsub))
    exact (mul_le_mul_of_nonneg_left h zero_le).trans ((by rw [mul_left_comm] :
      m*(c*(θ.prod κ) R) = c*(m*(θ.prod κ) R)).trans_le (mul_le_mul_of_nonneg_left hv zero_le))

end SelmerRank.HigherSiegel
