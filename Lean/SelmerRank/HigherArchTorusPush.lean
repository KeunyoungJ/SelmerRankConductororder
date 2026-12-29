import SelmerRank.HigherArchTorusBound

/-! The input lower bound is needed only for measurable rectangles. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace SelmerRank.HigherSiegel

theorem torus_push_measurable {A G T X : Type} [MeasurableSpace A] [MeasurableSpace G]
    [MeasureSpace T] [MeasurableSpace X] [SFinite (volume : Measure T)]
    (θ : Measure A) [SFinite θ] (μ : Measure G) (ν : Measure X) (w : X → ℝ≥0∞)
    (p : A → G) (hp : Measurable p) (U : Set A)
    (P B : Set T) (hum : MeasurableSet U)
    (hP : volume P ≠ 0) (hP' : volume P ≠ ⊤)
    (hB : volume B ≠ 0) (hB' : volume B ≠ ⊤)
    (η : ℝ≥0∞) (hη : η ≠ 0) (hη' : η ≠ ⊤)
    (F : T × A × T → X)
    (hD : ∀ E, MeasurableSet E → MeasurableSet (F '' (P ×ˢ ((p ⁻¹' E ∩ U) ×ˢ B))))
    (hd : ∀ x ∈ F '' (P ×ˢ (U ×ˢ B)), η⁻¹ ≤ w x)
    (hvol : ∀ S ⊆ U, MeasurableSet S →
      η⁻¹ * (volume P * (θ S * volume B)) ≤ ν (F '' (P ×ˢ (S ×ˢ B))))
    (hpush : ∀ E, MeasurableSet E →
      ν.withDensity w (F '' (P ×ˢ ((p ⁻¹' E ∩ U) ×ˢ B))) ≤ η * volume P * (μ E * (η * volume B))) :
    (θ.restrict U).map p ≤ η^4 • μ := by
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.map_apply hp hE,Measure.restrict_apply (hp hE),Measure.smul_apply,smul_eq_mul]
  let R := P ×ˢ ((p ⁻¹' E ∩ U) ×ˢ B)
  have hs : R ⊆ P ×ˢ (U ×ˢ B) := fun _ hx => ⟨hx.1,hx.2.1.2,hx.2.2⟩
  apply torus_scalar η _ _ _ _ hη hη' hP hP' hB hB'
  have h := hvol (p ⁻¹' E ∩ U) inter_subset_right ((hp hE).inter hum)
  exact (mul_le_mul_of_nonneg_left h zero_le).trans
    ((density_lower ν w _ (hD E hE) _ (fun x hx => hd x (Set.image_mono hs hx))).trans (hpush E hE))

end SelmerRank.HigherSiegel

