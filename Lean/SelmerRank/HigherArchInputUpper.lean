import SelmerRank.HigherArchInputRect
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart CubicWeilArch CubicWeilUnfold HigherWeilDerivative HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

theorem pair_density_upper (m n : ℕ) (η : ℝ≥0∞) (hη : 1 < η) :
    ∃ U ∈ 𝓝 (⟨fun _ => (1 : Matrix (Fin m) (Fin m) _),fun _ => (1 : Matrix (Fin n) (Fin n) _)⟩ :
      CubicWeilUnfold.Arch m K × CubicWeilUnfold.Arch n K), ∀ x ∈ U, matrixDensity m x.1 * matrixDensity n x.2 ≤ η := by
  let z : CubicWeilUnfold.Arch m K × CubicWeilUnfold.Arch n K := ⟨fun _ => (1 : Matrix (Fin m) (Fin m) _),fun _ => (1 : Matrix (Fin n) (Fin n) _)⟩
  have h₁ := (matrix_density_tendsto (K:=K) m).comp (continuous_fst.tendsto z)
  have h₂ := (matrix_density_tendsto (K:=K) n).comp (continuous_snd.tendsto z)
  have h := ENNReal.Tendsto.mul h₁ (Or.inl one_ne_zero) h₂ (Or.inl one_ne_zero)
  rw [one_mul] at h
  exact ⟨_, h.eventually (eventually_le_nhds hη),fun _ hx => hx⟩

theorem input_joint_upper (P : TorusFormula d m n)
    (hA : ∀ {R : Type} [CommRing R], P.A (0 : Fin d → R) = 1)
    (hB : ∀ {R : Type} [CommRing R], P.B (0 : Fin d → R) = 1)
    (L : (Axis d → mixedSpace K) →L[ℝ] (Axis d → mixedSpace K))
    (hL : HasStrictFDerivAt (inputChart P) L (mixedBase K d)) (hd : |L.det| = 1)
    (η : ℝ≥0) (hη : 1 < η) :
    ∃ U ∈ 𝓝 (mixedBase K d), ∀ T ⊆ U, MeasurableSet T →
      MeasurableSet (blockRows P.index '' (inputChart P '' T)) ∧
      ((rowVolume K m).prod (rowVolume K n))
        (blockRows P.index '' (inputChart P '' T)) ≤ (η:ℝ≥0∞) * volume T ∧
      (∀ x ∈ blockRows P.index '' (inputChart P '' T),
        matrixDensity m x.1 * matrixDensity n x.2 ≤ (η:ℝ≥0∞)) ∧
      (T ∈ 𝓝 (mixedBase K d) → blockRows P.index '' (inputChart P '' T) ∈
        𝓝 (blockRows P.index (inputChart P (mixedBase K d)))) := by
  obtain ⟨U,hU,hu⟩ := input_lower P L hL hd η hη
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : BorelSpace (mixedSpace K) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Axis d → mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Axis d => (volume : Measure (mixedSpace K)))
  obtain ⟨V₀,hV₀,hv₀⟩ := chart_image_le volume _ _ _ hL η (by rw [hd,ENNReal.ofReal_one]; exact_mod_cast hη)
  obtain ⟨V,hV,hv⟩ := pair_density_upper (K:=K) m n η (by exact_mod_cast hη)
  have hc : Continuous (blockRows (K:=K) P.index) := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro v <;>
      apply continuous_pi <;> intro i <;> apply continuous_pi <;> intro j
    · exact (continuous_apply v).comp (mixedTuple_continuous.comp
        (continuous_apply (P.index.symm (.inl (i,j)))))
    · exact (continuous_apply v).comp (mixedTuple_continuous.comp
        (continuous_apply (P.index.symm (.inr (i,j)))))
  have heq : blockRows P.index (inputChart P (mixedBase K d)) =
      (⟨fun _ => (1 : Matrix (Fin m) (Fin m) _),fun _ => (1 : Matrix (Fin n) (Fin n) _)⟩ :
        CubicWeilUnfold.Arch m K × CubicWeilUnfold.Arch n K) := by
    rw [input_base P hA hB,blockRows_pack]
    apply Prod.ext <;> funext v i j <;> by_cases h : i = j <;>
      simp [Matrix.one_apply,h,mixedTuple,archCompletionOfMixed]
  refine ⟨_,inter_mem hU (inter_mem hV₀ (hc.continuousAt.comp hL.continuousAt (heq.symm ▸ hV))),fun T hT htm => ?_⟩
  obtain ⟨hm,_,ho⟩ := hu T (hT.trans inter_subset_left) htm
  refine ⟨?_,?_,?_,?_⟩
  · rw [blockRows_image]
    exact hm.preimage (rowPack_continuous _).measurable
  · rw [blockRows_volume _ _ hm]
    exact hv₀ _ (hT.trans (inter_subset_right.trans inter_subset_left))
  · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact hv _ (hT ht).2.2
  · intro hn
    rw [blockRows_image]
    exact (rowPack_continuous _).continuousAt (by rw [rowPack_left]; exact ho hn)

theorem input_rect_upper (Q : TorusFormula d m n)
    (hA : ∀ {R : Type} [CommRing R], Q.A (0 : Fin d → R) = 1)
    (hB : ∀ {R : Type} [CommRing R], Q.B (0 : Fin d → R) = 1)
    (L : (Axis d → mixedSpace K) →L[ℝ] (Axis d → mixedSpace K))
    (hL : HasStrictFDerivAt (inputChart Q) L (mixedBase K d)) (hd : |L.det| = 1)
    (η : ℝ≥0) (hη : 1 < η) :
    ∃ V ∈ 𝓝 (mixedBase K d), ∀ P B : Set (mixedSpace K), ∀ U : Set (Space d K),
      MeasurableSet P → MeasurableSet B → MeasurableSet U → inputBox P B U ⊆ V →
      let D := (fun x : mixedSpace K × Space d K × mixedSpace K => inputRows Q x.1 x.2.1 x.2.2) ''
        (P ×ˢ (U ×ˢ B))
      MeasurableSet D ∧ ((rowVolume K m).prod (rowVolume K n)) D ≤
        (η:ℝ≥0∞) * (volume P * (volume U * volume B)) ∧
      (∀ x ∈ D, matrixDensity m x.1 * matrixDensity n x.2 ≤ (η:ℝ≥0∞)) ∧
      (inputBox P B U ∈ 𝓝 (mixedBase K d) → D ∈
        𝓝 (blockRows Q.index (inputChart Q (mixedBase K d)))) := by
  obtain ⟨V,hV,h⟩ := input_joint_upper Q hA hB L hL hd η hη
  refine ⟨V,hV,fun P B U hp hb hu hs => ?_⟩
  have hh := h _ hs ((hu.prod (hp.prod hb)).preimage (axisSource K d).measurable)
  rw [box_image,box_volume] at hh
  exact hh
theorem torus_lower (η : ℝ≥0∞) (hη : 1 < η) :
    ∃ U ∈ 𝓝 (1 : mixedSpace K), ∀ P ⊆ U, MeasurableSet P →
      PfaffianWeilTorus.archMeasure K (PfaffianWeilTorus.val ⁻¹' (mixedTuple '' P)) ≥ η⁻¹ * volume P := by
  have hc : mixedTuple (K:=K) 1 = 1 := by
    funext v
    simp [mixedTuple,archCompletionOfMixed]
  have ht := torus_density_tendsto (K:=K)
  have hη₀ : η⁻¹ < 1 := by simpa using (ENNReal.inv_lt_inv.mpr hη)
  have h := ht.eventually (eventually_ge_nhds hη₀)
  refine ⟨mixedTuple ⁻¹' {x | η⁻¹ ≤ torusDensity x}, mixedTuple_continuous.continuousAt
    (hc.symm ▸ h),fun P hP hm => ?_⟩
  have he : MeasurableEmbedding (mixedTuple (K:=K)) :=
    mixedTuple_continuous.measurable.measurableEmbedding mixedTuple_injective
  rw [torus_val_image P hm,torus_density_eq,←mixedTuple_image]
  exact density_lower _ _ _ (he.measurableSet_image.mpr hm) _ (by
    rintro _ ⟨x,hx,rfl⟩
    exact hP hx)
end SelmerRank.HigherSiegel
