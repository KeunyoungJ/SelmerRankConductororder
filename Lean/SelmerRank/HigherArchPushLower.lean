import SelmerRank.HigherArchTorusBound

/-! The reverse inequality on the group chart uses the same
rectangular torus cuts, restricted to the image neighborhood. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace SelmerRank.HigherSiegel

theorem torus_scalar_lower (η a b m g : ℝ≥0∞) (hη : η ≠ 0) (hη' : η ≠ ⊤)
    (ha : a ≠ 0) (ha' : a ≠ ⊤) (hb : b ≠ 0) (hb' : b ≠ ⊤)
    (h : η⁻¹*a * (g * (η⁻¹*b)) ≤ η * (η * (a * (m*b)))) :
    g ≤ η^4 * m := by
  apply (ENNReal.mul_le_mul_iff_left ha ha').mp
  apply (ENNReal.mul_le_mul_iff_right hb hb').mp
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ η^2 from zero_le)
  have he : η * η⁻¹ = 1 := ENNReal.mul_inv_cancel hη hη'
  calc
    _ = (η * η⁻¹)^2 * (b * (g*a)) := by rw [he,one_pow,one_mul]
    _ = η^2*(η⁻¹*a * (g * (η⁻¹*b))) := by ring
    _ ≤ η^2*(η * (η * (a * (m*b)))) := h'
    _ = _ := by ring

theorem torus_push_lower {A G T X : Type} [MeasurableSpace A] [MeasurableSpace G]
    [MeasureSpace T] [MeasurableSpace X] [SFinite (volume : Measure T)]
    (θ : Measure A) [SFinite θ] (μ : Measure G) (ν : Measure X) (w : X → ℝ≥0∞)
    (p : A → G) (hp : Measurable p) (U : Set A)
    (P B : Set T) (hum : MeasurableSet U)
    (hP : volume P ≠ 0) (hP' : volume P ≠ ⊤)
    (hB : volume B ≠ 0) (hB' : volume B ≠ ⊤)
    (η : ℝ≥0∞) (hη : η ≠ 0) (hη' : η ≠ ⊤)
    (F : T × A × T → X)
    (hD : ∀ E, MeasurableSet E → MeasurableSet (F '' (P ×ˢ ((p ⁻¹' E ∩ U) ×ˢ B))))
    (hd : ∀ x ∈ F '' (P ×ˢ (U ×ˢ B)), w x ≤ η)
    (hvol : ∀ S ⊆ U, MeasurableSet S →
      ν (F '' (P ×ˢ (S ×ˢ B))) ≤ η * (volume P * (θ S * volume B)))
    (hpush : ∀ E, MeasurableSet E →
      η⁻¹ * volume P * (μ (E ∩ p '' U) * (η⁻¹ * volume B)) ≤
        ν.withDensity w (F '' (P ×ˢ ((p ⁻¹' E ∩ U) ×ˢ B)))) :
    μ.restrict (p '' U) ≤ η^4 • (θ.restrict U).map p := by
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.restrict_apply hE,Measure.smul_apply,smul_eq_mul,Measure.map_apply hp hE,
    Measure.restrict_apply (hp hE)]
  let R := P ×ˢ ((p ⁻¹' E ∩ U) ×ˢ B)
  have hs : R ⊆ P ×ˢ (U ×ˢ B) := fun _ hx => ⟨hx.1,hx.2.1.2,hx.2.2⟩
  apply torus_scalar_lower η _ _ _ _ hη hη' hP hP' hB hB'
  have h := hvol (p ⁻¹' E ∩ U) inter_subset_right ((hp hE).inter hum)
  exact (hpush E hE).trans ((density_upper ν w _ (hD E hE) _
    (fun x hx => hd x (Set.image_mono hs hx))).trans (mul_le_mul_of_nonneg_left h zero_le))

end SelmerRank.HigherSiegel
