import SelmerRank.HigherArchAreaLower
import SelmerRank.HigherArchReparamLower

/-! Assemble the quotient and invariant charts, then remove their
arbitrary multiplicative slack in the area formula. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory NumberField Filter Topology Set
open scoped Classical NumberField ENNReal NNReal
namespace SelmerRank.HigherSiegel
open HigherWeilFiberVolume
variable {A G Z X : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [PolishSpace G] [BorelSpace G] [MeasurableSpace A]
  [TopologicalSpace A] [Zero A] [MeasurableSpace Z] [TopologicalSpace Z]
  [PolishSpace Z] [BorelSpace Z] [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]

theorem orbit_area_lower (θ : Measure A) [SFinite θ] (μ : Measure G) [SFinite μ]
    (κ : Measure Z) [SFinite κ] (ν : Measure X)
    (F : G × Z → X) (S : Set (G × Z)) (hS : MeasurableSet S) (hf : ContinuousOn F S)
    (p : A → G) (D : Set A) (f : A × Z → X)
    (J : ℝ≥0) (hJ : 0 < J)
    (hchart : ∀ g (η : ℝ≥0), 1 < η → ∀ U₀ ∈ 𝓝 (0 : A),
      ∃ U ∈ 𝓝 (0 : A), MeasurableSet U ∧ U ⊆ U₀ ∩ D ∧
        (fun t => p t * g) '' U ∈ 𝓝 g ∧ Measurable (fun t => p t * g) ∧
        μ.restrict ((fun t => p t * g) '' U) ≤ (η:ℝ≥0∞)^4 • (θ.restrict U).map (fun t => p t * g))
    (hcut : ∀ x ∈ S, ∀ c : ℝ≥0, c < J →
      ∃ U ∈ 𝓝 ((0 : A),x.2), InjOn f U ∧ ∀ T ⊆ U, c * (θ.prod κ) T ≤ ν (f '' T))
    (htranslate : ∀ g, ∃ e : X → X, Function.Injective e ∧
      (∀ T, ν (e '' T) = ν T) ∧ ∀ t ∈ D, ∀ z, F (p t*g,z) = e (f (t,z))) :
    J * (μ.prod κ) S ≤ (∫⁻ y, count F S y ∂ν) := by
  apply sharp_area_ge _ _ _ _ hS hf
  intro η hη x hx
  let a := η.toNNReal
  have ha : 1 < a := by simpa [a] using (Real.toNNReal_lt_toNNReal_iff (zero_lt_one.trans hη)).mpr hη
  have he : (a:ℝ≥0∞) = ENNReal.ofReal η := rfl
  obtain ⟨V,hV,hi,hv⟩ := hcut x hx (a⁻¹*J) (mul_lt_of_lt_one_left hJ (inv_lt_one_of_one_lt₀ ha))
  obtain ⟨U₀,h₀,W,hW,hs⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨B,hB,ho,hb⟩ := mem_nhds_iff.mp hW
  obtain ⟨U,_,hm,hu,hn,hp,hpush⟩ := hchart x.1 a ha U₀ h₀
  obtain ⟨e,hei,hev,heq⟩ := htranslate x.1
  have hs' : U ×ˢ B ⊆ V :=
    fun _ hz => hs ⟨(hu hz.1).1,hB hz.2⟩
  have hEq : EqOn (F ∘ Prod.map (fun t => p t * x.1) id) (e ∘ f) (U ×ˢ B) :=
    fun y hy => heq _ (hu hy.1).2 y.2
  rw [←he]
  obtain ⟨O,ho,hx,hiO,hO⟩ := local_reparam_lower θ μ κ ν F S _ U B hm ho.measurableSet x
    (prod_mem_nhds hn (ho.mem_nhds hb)) hp _ ((↑(a⁻¹*J : ℝ≥0)):ℝ≥0∞) hpush (by
    intro y hy z hz eq
    exact hi (hs' hy) (hs' hz) (hei ((hEq hy).symm.trans (eq.trans (hEq hz))))) (by
    intro T hT
    rw [(hEq.mono hT).image_eq,Set.image_comp,hev]
    exact hv T (hT.trans hs'))
  refine ⟨O,ho,hx,hiO,fun T hT hm => ?_⟩
  have h := mul_le_mul' (le_refl (a:ℝ≥0∞)) (hO T hT hm)
  rw [←mul_assoc,ENNReal.coe_mul,ENNReal.coe_inv (zero_lt_one.trans ha).ne',
    ←mul_assoc,ENNReal.mul_inv_cancel (by positivity) ENNReal.coe_ne_top,one_mul,←mul_assoc,←pow_succ'] at h
  exact h

end SelmerRank.HigherSiegel

