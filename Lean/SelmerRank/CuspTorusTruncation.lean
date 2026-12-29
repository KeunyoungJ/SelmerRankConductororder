import SelmerRank.CuspTorusCoordinates

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators

namespace SelmerRank

/-- Integrate the actual nonempty-zero-set bound and the empty-zero-set
torus tail. The measurable count density may include arbitrary weights
between zero and one, or bounded compact factors, in its pointwise bound. -/
theorem cuspTail_bound_of_boxDensity {D : CuspData} {r scale : ℕ}
    (hr : 0<r) (hscale : 0<scale) (hD : D.TorusCompatible r scale)
    (assign : ∀ U, D.DownClosed U → (∀ b ∈ D.forbidden, ¬ b ⊆ U) →
      ∀ j ∈ D.simple, ∃ f, D.Assignment U j f)
    (t c ε C : ℝ) (ht : 0≤t) (hc : c≤0) (hε : 0<ε) (hε' : ε≤1/10) (hC : 0≤C)
    (f : (Fin r → ℝ) → ℝ) (hf : AEStronglyMeasurable f (cuspTorusMeasure r))
    (hbox : ∀ᵐ s ∂cuspTorusMeasure r, 0≤f s ∧ f s≤C*cuspBoxDensity D r scale s t c ∧
      (f s≠0 → (s ∈ cuspTorusTail r (Real.exp (ε*t))) ∧
        ∀ b ∈ D.forbidden, ¬ b ⊆ forcedZeroSet D r scale (cuspLogCoordinates s) t c)) :
    Integrable f (cuspTorusMeasure r) ∧
      (∫ s, f s ∂cuspTorusMeasure r) ≤ C*((r:ℝ)+Real.exp (-(D.coords.card:ℝ)*c)*(2*(r:ℝ))^r) *
        Real.exp (((D.coords.card:ℝ)-ε)*t) := by
  let a : ℝ := 1/(2*(r:ℝ))
  let M := Real.exp (ε*t)
  let d : ℝ := D.coords.card
  have ha : 0<a := by dsimp [a]; positivity
  have hM : 1≤M := Real.one_le_exp (mul_nonneg hε.le ht)
  let g₁ := fun s => Real.exp (d*t)*(cuspTorusTail r M).indicator (cuspTorusDensity r 1) s
  let g₂ := fun s => Real.exp (d*(t-c)-t/10)*cuspTorusDensity r a s
  let g := fun s => C*(g₁ s+g₂ s)
  have hg₁ : Integrable g₁ (cuspTorusMeasure r) :=
    ((cuspTorusDensity_integrable r 1 zero_lt_one).indicator (cuspTorusTail_measurable r M)).const_mul _
  have hg₂ : Integrable g₂ (cuspTorusMeasure r) :=
    (cuspTorusDensity_integrable r a ha).const_mul _
  have hg : Integrable g (cuspTorusMeasure r) := (hg₁.add hg₂).const_mul _
  have hle : f≤ᵐ[cuspTorusMeasure r] g := by
    filter_upwards [hbox,cuspTorusMeasure_ae r,cuspTorusDensity_nonneg r 1,cuspTorusDensity_nonneg r a] with s hs hpos hn₁ hn₂
    have h₁ : 0≤g₁ s := mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => hn₁) s)
    have h₂ : 0≤g₂ s := mul_nonneg (Real.exp_pos _).le hn₂
    have hgpos : 0≤g s := mul_nonneg hC (add_nonneg h₁ h₂)
    by_cases hz : f s=0
    · rw [hz]; exact hgpos
    · obtain ⟨htail,hgood⟩ := hs.2.2 hz
      have h1 (i : Fin r) : 1≤s i := (hpos i).le
      by_cases hempty : forcedZeroSet D r scale (cuspLogCoordinates s) t c=∅
      · have h := cuspBoxDensity_empty_bound hD hscale s h1 t c hempty
        have he : g₁ s=Real.exp (d*t)*cuspTorusDensity r 1 s := by
          dsimp [g₁,M]
          rw [indicator_of_mem htail]
        exact hs.2.1.trans (mul_le_mul_of_nonneg_left (h.trans (by rw [he]; exact le_add_of_nonneg_right h₂)) hC)
      · have h := cuspBoxDensity_nonempty_bound hr hscale hD assign s h1 t c hc
          (Finset.nonempty_iff_ne_empty.mpr hempty) hgood
        exact hs.2.1.trans (mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_left h₁)) hC)
  have hfint : Integrable f (cuspTorusMeasure r) :=
    hg.mono_nonneg hf (hbox.mono (fun _ hs=>hs.1)) hle
  refine ⟨hfint,(integral_mono_ae hfint hg hle).trans ?_⟩
  have h₁ : (∫ s, g₁ s ∂cuspTorusMeasure r) ≤ (r:ℝ)*Real.exp ((d-ε)*t) := by
    unfold g₁
    rw [integral_const_mul]
    have htail := cuspTorusTail_integral r 1 M zero_lt_one hM
    simp only [div_one,one_pow,mul_one] at htail
    refine (mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le).trans_eq ?_
    dsimp [M]
    rw [← Real.exp_mul]
    rw [show ε*t*(-1) = -(ε*t) by ring,show Real.exp (d*t)*(↑r*Real.exp (-(ε*t))) =
      (r:ℝ)*(Real.exp (d*t)*Real.exp (-(ε*t))) by ring,← Real.exp_add]
    congr 2
    ring
  have h₂ : (∫ s, g₂ s ∂cuspTorusMeasure r) ≤
      Real.exp (-d*c)*(2*(r:ℝ))^r*Real.exp ((d-ε)*t) := by
    unfold g₂
    rw [integral_const_mul]
    have hdens : (∫ s, cuspTorusDensity r a s ∂cuspTorusMeasure r)=(1/a)^r :=
      cuspProductIntegral r a ha
    rw [hdens,show 1/a=2*(r:ℝ) by dsimp [a]; rw [one_div_div,div_one]]
    rw [show Real.exp (-d*c)*(2*(r:ℝ))^r*Real.exp ((d-ε)*t) =
      Real.exp (-d*c+(d-ε)*t)*(2*(r:ℝ))^r by rw [Real.exp_add]; ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hε' ht]
  unfold g
  rw [integral_const_mul,integral_add hg₁ hg₂]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC).trans_eq ?_
  dsimp [d]
  ring

end SelmerRank
