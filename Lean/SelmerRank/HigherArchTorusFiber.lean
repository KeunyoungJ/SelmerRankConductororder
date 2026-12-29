import SelmerRank.HigherArchHaar

/-! The last torus in the adelic Borel section may differ from the
smooth lift by an arbitrary scalar. Estimate each fiber separately. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace SelmerRank.HigherSiegel

variable {T G X : Type} [Group T] [MeasurableSpace T] [MeasurableSpace G] [MeasurableSpace X]

theorem torus_fiber (τ : Measure T) [SFinite τ] (μ : Measure G) [SFinite μ]
    (Y : T × G × T → X) (hY : Measurable Y) (hτ : ∀ t, MeasurePreserving (t * ·) τ τ)
    (D : Set X) (hD : MeasurableSet D) (P B : Set T) (E : Set G)
    (hP : MeasurableSet P) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (h : ∀ a g, (∃ b, Y (a,g,b) ∈ D) → a ∈ P ∧ g ∈ E ∧
      ∃ c, ∀ b, Y (a,g,b) ∈ D → c*b ∈ B) :
    (τ.prod (μ.prod τ)) (Y ⁻¹' D) ≤ τ P * (μ E * τ B) := by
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
    by_cases hb : ∃ b, Y (a,g,b) ∈ D
    · obtain ⟨_,hg,c,hc⟩ := h a g hb
      rw [indicator_of_mem hg]
      exact (measure_mono (t := (c * ·) ⁻¹' B) (fun b hb => hc b hb)).trans_eq
        ((hτ c).measure_preimage hB.nullMeasurableSet)
    · have he : Prod.mk g ⁻¹' (Prod.mk a ⁻¹' (Y ⁻¹' D)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun b h => hb ⟨b,h⟩
      simp [he]
  · have he : Prod.mk a ⁻¹' (Y ⁻¹' D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun z hz => ha (h a z.1 ⟨z.2,hz⟩).1
    simp [he,ha]


theorem torus_image {A : Type} (τ : Measure T) [SFinite τ] (μ : Measure G) [SFinite μ]
    (ν : Measure X) (Y : T × G × T → X) (hY : MeasurePreserving Y (τ.prod (μ.prod τ)) ν)
    (hτ : ∀ t, MeasurePreserving (t * ·) τ τ)
    (F : T × A × T → X) (p : A → G) (U : Set A) (P B : Set T) (E : Set G)
    (hP : MeasurableSet P) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hF : MeasurableSet (F '' (P ×ˢ (U ×ˢ B)))) (hi : InjOn p U) (hu : p '' U ⊆ E)
    (h : ∀ a g b a' t b', t ∈ U → Y (a,g,b) = F (a',t,b') →
      a = a' ∧ g = p t ∧ ∃ c : T, c*b = b' ∧ ∀ d d', Y (a,g,d) = F (a',t,d') → c*d = d') :
    ν (F '' (P ×ˢ (U ×ˢ B))) ≤ τ P * (μ E * τ B) := by
  rw [←hY.map_eq,Measure.map_apply hY.measurable hF]
  apply torus_fiber τ μ Y hY.measurable hτ _ hF P B E hP hB hE
  rintro a g ⟨b,⟨⟨a',t,b'⟩,⟨ha,ht,hb⟩,e⟩⟩
  obtain ⟨rfl,hg,c,_,hc⟩ := h _ _ _ _ _ _ ht e.symm
  refine ⟨ha,hg.symm ▸ hu ⟨t,ht,rfl⟩,c,?_⟩
  rintro d ⟨⟨a'',u,d'⟩,⟨_,hu',hd⟩,e'⟩
  obtain ⟨rfl,hg',_⟩ := h _ _ _ _ _ _ hu' e'.symm
  have eq : t = u := hi ht hu' (hg.symm.trans hg')
  subst u
  rw [hc d d' e'.symm]
  exact hd

end SelmerRank.HigherSiegel
