import SelmerRank.HigherArchDerivative
import SelmerRank.HigherArchChartCut

/-! The identity chart uses the actual mixed-space volume on both sides. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField ENNReal NNReal
namespace SelmerRank.HigherSiegel
open HigherWeilDerivative HigherWeilLattice QuarticPoint
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}

def axisSource (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (Axis m → mixedSpace K) ≃ᵐ (Space m K × ArchPair K) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Axis m => mixedSpace K)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.finTwoArrow)

theorem axisSource_preserving (K : Type) [Field K] [NumberField K] (m : ℕ) :
    MeasurePreserving (axisSource K m) volume volume := by
  have h := measurePreserving_sumPiEquivProdPi (fun _ : Axis m => (volume : Measure (mixedSpace K)))
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : SigmaFinite (volume : Measure (Space m K)) :=
    inferInstanceAs (SigmaFinite (Measure.pi (fun _ : Fin m => (volume : Measure (mixedSpace K)))))
  exact ((MeasurePreserving.id (volume : Measure (Space m K))).prod (volume_preserving_finTwoArrow (mixedSpace K))).comp h

def axisTarget (K : Type) [Field K] [NumberField K] (e : Axis m ≃ Fin n) :
    (Axis m → mixedSpace K) ≃ᵐ Space n K :=
  MeasurableEquiv.piCongrLeft (fun _ => mixedSpace K) e

theorem axisTarget_preserving (K : Type) [Field K] [NumberField K] (e : Axis m ≃ Fin n) :
    MeasurePreserving (axisTarget K e) volume volume :=
  measurePreserving_piCongrLeft (fun _ => (volume : Measure (mixedSpace K))) e


theorem chart_transfer {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (κ : Measure Z)
    (a : X ≃ᵐ Y) (b : X ≃ᵐ Z) (ha : MeasurePreserving a μ ν)
    (hb : MeasurePreserving b μ κ) (f : X → X) (U : Set X) (m : ℝ≥0∞)
    (hi : Set.InjOn f U) (hv : ∀ T ⊆ U, μ (f '' T) ≤ m * μ T) :
    Set.InjOn (b ∘ f ∘ a.symm) (a.symm ⁻¹' U) ∧
    ∀ T ⊆ a.symm ⁻¹' U, κ ((b ∘ f ∘ a.symm) '' T) ≤ m * ν T := by
  constructor
  · intro x hx y hy h
    exact a.symm.injective (hi hx hy (b.injective h))
  · intro T hT
    have h := hv (a.symm '' T) (Set.image_subset_iff.mpr hT)
    rw [Set.image_comp, Set.image_comp, ←hb.map_eq, b.map_apply,
      Set.preimage_image_eq _ b.injective, ←ha.map_eq, a.map_apply]
    rw [show a ⁻¹' T = a.symm '' T by
      ext x
      exact ⟨fun hx => ⟨a x,hx,a.symm_apply_apply x⟩, by rintro ⟨y,hy,rfl⟩; simpa using hy⟩]
    exact h

theorem mixed_cut (f : RealPlaces K → (Axis m → ℝ) → Axis m → ℝ)
    (g : ComplexPlaces K → (Axis m → ℂ) → Axis m → ℂ) (x : Axis m → mixedSpace K)
    (J : ℚ) (hJ : J ≠ 0)
    (hf : ∀ v, ∃ L : (Axis m → ℝ) →L[ℝ] (Axis m → ℝ),
      HasStrictFDerivAt (f v) L ((placeEquiv K _ x).1 v) ∧ L.det = (J:ℝ))
    (hg : ∀ v, ∃ L : (Axis m → ℂ) →L[ℂ] (Axis m → ℂ),
      HasStrictFDerivAt (g v) L ((placeEquiv K _ x).2 v) ∧ L.det = (J:ℂ))
    (c : ℝ≥0) (hc : ENNReal.ofReal (‖(J:ℝ)‖^Module.finrank ℚ K) < c) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ Set.InjOn (mixedMap f g) U ∧
      ∀ T ⊆ U, volume (mixedMap f g '' T) ≤ c * volume T := by
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : BorelSpace (mixedSpace K) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Axis m → mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Axis m => (volume : Measure (mixedSpace K)))
  obtain ⟨L,hL,hd⟩ := mixed_derivative f g x J hf hg
  have hz : L.det ≠ 0 := by
    rw [← abs_ne_zero,hd]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Rat.cast_ne_zero.mpr hJ))
  exact chart_cut volume _ _ L hL hz c (hd.symm ▸ hc)

end SelmerRank.HigherSiegel
