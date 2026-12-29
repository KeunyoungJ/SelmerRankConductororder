import SelmerRank.HigherArchArea

/-! Local transfer of the chart estimate to arbitrary measurable cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set Topology Filter
open scoped ENNReal
namespace SelmerRank.HigherSiegel
variable {A G Z X : Type} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Z]
  [MeasurableSpace X] [TopologicalSpace G] [TopologicalSpace Z]

theorem local_reparam (θ : Measure A) [SFinite θ] (μ : Measure G) (κ : Measure Z) [SFinite κ]
    (ν : Measure X) (f : G × Z → X) (S : Set (G × Z)) (p : A → G)
    (U : Set A) (V : Set Z) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (x : G × Z) (hx : (p '' U) ×ˢ V ∈ 𝓝 x) (hp : Measurable p)
    (c m : ℝ≥0∞) (hpush : (θ.restrict U).map p ≤ c • μ)
    (hI : InjOn (f ∘ Prod.map p id) (U ×ˢ V))
    (hvol : ∀ T ⊆ U ×ˢ V, ν ((f ∘ Prod.map p id) '' T) ≤ m * (θ.prod κ) T) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ InjOn f (S ∩ O) ∧
      ∀ T ⊆ S ∩ O, MeasurableSet T → ν (f '' T) ≤ (m*c) * (μ.prod κ) T := by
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
    rw [mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left (prod_reparam θ μ κ p U V hU hV c hpush hp T hm) zero_le)

end SelmerRank.HigherSiegel
