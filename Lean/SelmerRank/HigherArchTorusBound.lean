import SelmerRank.HigherArchTorusFiber

/-! The additive chart cut has one lower Jacobian factor and one
lower matrix-density factor. Each torus gives one upper factor. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace SelmerRank.HigherSiegel

theorem torus_scalar (η a b m g : ℝ≥0∞) (hη : η ≠ 0) (hη' : η ≠ ⊤)
    (ha : a ≠ 0) (ha' : a ≠ ⊤) (hb : b ≠ 0) (hb' : b ≠ ⊤)
    (h : η⁻¹ * (η⁻¹ * (a * (m * b))) ≤ η*a * (g * (η*b))) :
    m ≤ η^4 * g := by
  apply (ENNReal.mul_le_mul_iff_left ha ha').mp
  apply (ENNReal.mul_le_mul_iff_right hb hb').mp
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ η^2 from zero_le)
  have he (x : ℝ≥0∞) : η * (η⁻¹ * x) = x := by rw [←mul_assoc,ENNReal.mul_inv_cancel hη hη',one_mul]
  rw [sq,mul_assoc η η,he,he] at h'
  exact (show b * (m*a) = a * (m*b) by ring).trans_le (h'.trans_eq (by ring))

theorem density_lower {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ≥0∞)
    (S : Set X) (hS : MeasurableSet S) (c : ℝ≥0∞) (h : ∀ x ∈ S, c ≤ w x) :
    c * μ S ≤ μ.withDensity w S := by
  rw [withDensity_apply _ hS,←setLIntegral_const]
  exact setLIntegral_mono' hS h

theorem density_upper {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ≥0∞)
    (S : Set X) (hS : MeasurableSet S) (c : ℝ≥0∞) (h : ∀ x ∈ S, w x ≤ c) :
    μ.withDensity w S ≤ c * μ S := by
  rw [withDensity_apply _ hS,←setLIntegral_const]
  exact setLIntegral_mono' hS h


theorem torus_push {A G T X : Type} [MeasurableSpace A] [MeasurableSpace G]
    [MeasureSpace T] [MeasurableSpace X] [SFinite (volume : Measure T)]
    (θ : Measure A) [SFinite θ] (μ : Measure G) (ν : Measure X) (w : X → ℝ≥0∞)
    (p : A → G) (hp : Measurable p) (U : Set A)
    (P B : Set T) (hP : volume P ≠ 0) (hP' : volume P ≠ ⊤)
    (hB : volume B ≠ 0) (hB' : volume B ≠ ⊤)
    (η : ℝ≥0∞) (hη : η ≠ 0) (hη' : η ≠ ⊤)
    (F : T × A × T → X)
    (hD : ∀ E, MeasurableSet E → MeasurableSet (F '' (P ×ˢ ((p ⁻¹' E ∩ U) ×ˢ B))))
    (hd : ∀ x ∈ F '' (P ×ˢ (U ×ˢ B)), η⁻¹ ≤ w x)
    (hvol : ∀ R ⊆ P ×ˢ (U ×ˢ B),
      η⁻¹ * (volume.prod (θ.prod volume)) R ≤ ν (F '' R))
    (hpush : ∀ E, MeasurableSet E →
      ν.withDensity w (F '' (P ×ˢ ((p ⁻¹' E ∩ U) ×ˢ B))) ≤ η * volume P * (μ E * (η * volume B))) :
    (θ.restrict U).map p ≤ η^4 • μ := by
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.map_apply hp hE,Measure.restrict_apply (hp hE),Measure.smul_apply,smul_eq_mul]
  let R := P ×ˢ ((p ⁻¹' E ∩ U) ×ˢ B)
  have hs : R ⊆ P ×ˢ (U ×ˢ B) := fun _ hx => ⟨hx.1,hx.2.1.2,hx.2.2⟩
  apply torus_scalar η _ _ _ _ hη hη' hP hP' hB hB'
  have h := hvol R hs
  rw [show R = P ×ˢ ((p ⁻¹' E ∩ U) ×ˢ B) from rfl,Measure.prod_prod,Measure.prod_prod] at h
  exact (mul_le_mul_of_nonneg_left h zero_le).trans
    ((density_lower ν w _ (hD E hE) _ (fun x hx => hd x (Set.image_mono hs hx))).trans (hpush E hE))

end SelmerRank.HigherSiegel
