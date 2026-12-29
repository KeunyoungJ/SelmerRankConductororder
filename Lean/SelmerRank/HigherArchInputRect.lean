import SelmerRank.HigherArchInputMap

/-! Pulling a rectangular torus cut back to the additive chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart CubicWeilArch CubicWeilUnfold HigherWeilDerivative HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

def inputBox (P B : Set (mixedSpace K)) (U : Set (Space d K)) :=
  axisSource K d ⁻¹' (U ×ˢ (P ×ˢ B))

theorem box_volume (P B : Set (mixedSpace K)) (U : Set (Space d K)) :
    volume (inputBox P B U) = volume P * (volume U * volume B) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  unfold inputBox
  rw [(axisSource_preserving K d).measure_preimage_equiv]
  change ((volume : Measure (Space d K)).prod ((volume : Measure (mixedSpace K)).prod volume))
    (U ×ˢ (P ×ˢ B)) = _
  rw [Measure.prod_prod, Measure.prod_prod]
  ring

theorem box_image (Q : TorusFormula d m n) (P B : Set (mixedSpace K)) (U : Set (Space d K)) :
    blockRows Q.index '' (inputChart Q '' inputBox P B U) =
      (fun x : mixedSpace K × Space d K × mixedSpace K => inputRows Q x.1 x.2.1 x.2.2) ''
        (P ×ˢ (U ×ˢ B)) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,⟨hu,hp,hb⟩,rfl⟩,rfl⟩
    refine ⟨((axisSource K d x).2.1,(axisSource K d x).1,(axisSource K d x).2.2),⟨hp,hu,hb⟩,?_⟩
    unfold inputRows
    have he : Sum.elim (axisSource K d x).1 ![(axisSource K d x).2.1,(axisSource K d x).2.2] = x := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => fin_cases i <;> rfl
    exact congrArg (blockRows Q.index ∘ inputChart Q) he
  · rintro ⟨⟨a,t,b⟩,⟨hp,ht,hb⟩,rfl⟩
    exact ⟨_,⟨Sum.elim t ![a,b],⟨ht,hp,hb⟩,rfl⟩,rfl⟩


theorem input_rect (Q : TorusFormula d m n)
    (hA : ∀ {R : Type} [CommRing R], Q.A (0 : Fin d → R) = 1)
    (hB : ∀ {R : Type} [CommRing R], Q.B (0 : Fin d → R) = 1)
    (L : (Axis d → mixedSpace K) →L[ℝ] (Axis d → mixedSpace K))
    (hL : HasStrictFDerivAt (inputChart Q) L (mixedBase K d)) (hd : |L.det| = 1)
    (η : ℝ≥0) (hη : 1 < η) :
    ∃ V ∈ 𝓝 (mixedBase K d), ∀ P B : Set (mixedSpace K), ∀ U : Set (Space d K),
      MeasurableSet P → MeasurableSet B → MeasurableSet U → inputBox P B U ⊆ V →
      let D := (fun x : mixedSpace K × Space d K × mixedSpace K => inputRows Q x.1 x.2.1 x.2.2) ''
        (P ×ˢ (U ×ˢ B))
      MeasurableSet D ∧ (η:ℝ≥0∞)⁻¹ * (volume P * (volume U * volume B)) ≤
        ((rowVolume K m).prod (rowVolume K n)) D ∧
      (∀ x ∈ D, (η:ℝ≥0∞)⁻¹ ≤ matrixDensity m x.1 * matrixDensity n x.2) ∧
      (inputBox P B U ∈ 𝓝 (mixedBase K d) → D ∈
        𝓝 (blockRows Q.index (inputChart Q (mixedBase K d)))) := by
  obtain ⟨V,hV,h⟩ := input_joint Q hA hB L hL hd η hη
  refine ⟨V,hV,fun P B U hp hb hu hs => ?_⟩
  have hh := h _ hs ((hu.prod (hp.prod hb)).preimage (axisSource K d).measurable)
  rw [box_image,box_volume] at hh
  exact hh

end SelmerRank.HigherSiegel
