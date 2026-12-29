import SelmerRank.HigherArchTorusImage

/-! Reverse torus comparison. The entire last torus fiber of a
fixed image point can be translated by one scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace SelmerRank.HigherSiegel

variable {T G X : Type} [Group T] [MeasurableSpace T] [MeasurableSpace G] [MeasurableSpace X]

theorem torus_fiber_lower (τ : Measure T) [SFinite τ] (μ : Measure G) [SFinite μ]
    (Y : T × G × T → X) (hY : Measurable Y) (hτ : ∀ t, MeasurePreserving (t * ·) τ τ)
    (D : Set X) (hD : MeasurableSet D) (P B : Set T) (E : Set G)
    (hP : MeasurableSet P) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (h : ∀ a ∈ P, ∀ g ∈ E, ∃ c, ∀ b ∈ B, Y (a,g,c*b) ∈ D) :
    τ P * (μ E * τ B) ≤ (τ.prod (μ.prod τ)) (Y ⁻¹' D) := by
  rw [Measure.prod_apply (hD.preimage hY),mul_comm (τ P),←lintegral_indicator_const hP]
  apply lintegral_mono
  intro a
  dsimp only
  rw [Measure.prod_apply ((hD.preimage hY).preimage measurable_prodMk_left)]
  by_cases ha : a ∈ P
  · rw [indicator_of_mem ha,mul_comm (μ E),←lintegral_indicator_const hE]
    apply lintegral_mono
    intro g
    dsimp only
    by_cases hg : g ∈ E
    · obtain ⟨c,hc⟩ := h a ha g hg
      rw [indicator_of_mem hg,←(hτ c⁻¹).measure_preimage hB.nullMeasurableSet]
      apply measure_mono
      intro b hb
      exact (show c*(c⁻¹*b) = b by group) ▸ hc _ hb
    · rw [indicator_of_notMem hg]
      exact zero_le
  · rw [indicator_of_notMem ha]
    exact zero_le

theorem torus_image_lower {A : Type} (τ : Measure T) [SFinite τ] (μ : Measure G) [SFinite μ]
    (ν : Measure X) (Y : T × G × T → X) (hY : MeasurePreserving Y (τ.prod (μ.prod τ)) ν)
    (hτ : ∀ t, MeasurePreserving (t * ·) τ τ)
    (F : T × A × T → X) (p : A → G) (U : Set A) (P B : Set T) (E : Set G)
    (hP : MeasurableSet P) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hF : MeasurableSet (F '' (P ×ˢ (U ×ˢ B)))) (hu : E ⊆ p '' U)
    (h : ∀ a t, t ∈ U → ∃ c, ∀ b, Y (a,p t,c*b) = F (a,t,b)) :
    τ P * (μ E * τ B) ≤ ν (F '' (P ×ˢ (U ×ˢ B))) := by
  rw [←hY.map_eq,Measure.map_apply hY.measurable hF]
  apply torus_fiber_lower τ μ Y hY.measurable hτ _ hF P B E hP hB hE
  intro a ha g hg
  obtain ⟨t,ht,rfl⟩ := hu hg
  obtain ⟨c,hc⟩ := h a t ht
  exact ⟨c,fun b hb => ⟨(a,t,b),⟨ha,ht,hb⟩,(hc b).symm⟩⟩

end SelmerRank.HigherSiegel
