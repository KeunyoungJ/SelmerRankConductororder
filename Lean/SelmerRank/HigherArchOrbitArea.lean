import SelmerRank.HigherArchSharp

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
  [SecondCountableTopology G] [OpensMeasurableSpace G] [MeasurableSpace A]
  [TopologicalSpace A] [Zero A] [MeasurableSpace Z] [TopologicalSpace Z]
  [SecondCountableTopology Z] [BorelSpace Z] [MeasurableSpace X]

theorem orbit_area (θ : Measure A) [SFinite θ] (μ : Measure G)
    (κ : Measure Z) [SFinite κ] (ν : Measure X)
    (F : G × Z → X) (S : Set (G × Z)) (hS : MeasurableSet S)
    (p : A → G) (D : Set A) (f : A × Z → X)
    (J : ℝ≥0) (hJ : 0 < J)
    (hchart : ∀ g (η : ℝ≥0), 1 < η → ∀ U₀ ∈ 𝓝 (0 : A),
      ∃ U ∈ 𝓝 (0 : A), MeasurableSet U ∧ U ⊆ U₀ ∩ D ∧
        (fun t => p t * g) '' U ∈ 𝓝 g ∧ Measurable (fun t => p t * g) ∧
        (θ.restrict U).map (fun t => p t * g) ≤ (η:ℝ≥0∞)^4 • μ)
    (hcut : ∀ x ∈ S, ∀ c : ℝ≥0, J < c →
      ∃ U ∈ 𝓝 ((0 : A),x.2), InjOn f U ∧ ∀ T ⊆ U, ν (f '' T) ≤ c * (θ.prod κ) T)
    (htranslate : ∀ g, ∃ e : X → X, Function.Injective e ∧
      (∀ T, ν (e '' T) = ν T) ∧ ∀ t ∈ D, ∀ z, F (p t*g,z) = e (f (t,z))) :
    (∫⁻ y, count F S y ∂ν) ≤ J * (μ.prod κ) S := by
  apply sharp_area _ _ _ _ hS
  intro η hη x hx
  let a := η.toNNReal
  have ha : 1 < a := by simpa [a] using (Real.toNNReal_lt_toNNReal_iff (zero_lt_one.trans hη)).mpr hη
  have he : (a:ℝ≥0∞) = ENNReal.ofReal η := rfl
  obtain ⟨V,hV,hi,hv⟩ := hcut x hx (a*J) (lt_mul_of_one_lt_left hJ ha)
  obtain ⟨U₀,h₀,W,hW,hs⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨B,hB,ho,hb⟩ := mem_nhds_iff.mp hW
  obtain ⟨U,_,hm,hu,hn,hp,hpush⟩ := hchart x.1 a ha U₀ h₀
  obtain ⟨e,hei,hev,heq⟩ := htranslate x.1
  have hs' : U ×ˢ B ⊆ V :=
    fun _ hz => hs ⟨(hu hz.1).1,hB hz.2⟩
  have hEq : EqOn (F ∘ Prod.map (fun t => p t * x.1) id) (e ∘ f) (U ×ˢ B) :=
    fun y hy => heq _ (hu hy.1).2 y.2
  rw [←he,←ENNReal.coe_mul]
  refine local_reparam θ μ κ ν F S _ U B hm ho.measurableSet x
    (prod_mem_nhds hn (ho.mem_nhds hb)) hp _ _ hpush ?_ ?_
  · intro y hy z hz eq
    exact hi (hs' hy) (hs' hz) (hei ((hEq hy).symm.trans (eq.trans (hEq hz))))
  · intro T hT
    rw [(hEq.mono hT).image_eq,Set.image_comp,hev]
    exact hv T (hT.trans hs')

end SelmerRank.HigherSiegel
