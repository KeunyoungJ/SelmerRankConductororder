import SelmerRank.HigherArchRowPack

/-! The full matrix chart has additive determinant of norm one.
A local lower estimate applies to every measurable cut. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart CubicWeilArch CubicWeilUnfold HigherWeilDerivative
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

def mixedBase (K : Type) [Field K] [NumberField K] (d : ℕ) : Axis d → mixedSpace K :=
  Sum.elim 0 (fun _ => 1)

def inputChart (P : TorusFormula d m n) (x : Axis d → mixedSpace K) : Axis d → mixedSpace K :=
  mixedMap (fun _ => P.chart) (fun _ => P.chart) x

theorem input_derivative (P : TorusFormula d m n) (J : ℤ) (hJ : IsUnit J)
    (hr : ∃ L : (Axis d → ℝ) →L[ℝ] (Axis d → ℝ),
      HasStrictFDerivAt P.chart L (torusBase d) ∧ L.det = (J:ℝ))
    (hc : ∃ L : (Axis d → ℂ) →L[ℂ] (Axis d → ℂ),
      HasStrictFDerivAt P.chart L (torusBase d) ∧ L.det = (J:ℂ)) :
    ∃ L : (Axis d → mixedSpace K) →L[ℝ] (Axis d → mixedSpace K),
      HasStrictFDerivAt (inputChart P) L (mixedBase K d) ∧ |L.det| = 1 := by
  have h₁ (v : RealPlaces K) : (placeEquiv K (Axis d) (mixedBase K d)).1 v = torusBase d := by
    funext i; cases i <;> rfl
  have h₂ (v : ComplexPlaces K) : (placeEquiv K (Axis d) (mixedBase K d)).2 v = torusBase d := by
    funext i; cases i <;> rfl
  obtain ⟨L,hL,hd⟩ := mixed_derivative (K:=K) (fun _ => P.chart) (fun _ => P.chart)
    (mixedBase K d) (J:ℚ) (fun v => by rw [Rat.cast_intCast,h₁ v]; exact hr) (fun v => by rw [Rat.cast_intCast,h₂ v]; exact hc)
  refine ⟨L,hL,?_⟩
  rw [hd]
  rcases Int.isUnit_iff.mp hJ with rfl|rfl <;> simp


theorem input_four : ∃ L : (Axis 18 → mixedSpace K) →L[ℝ] (Axis 18 → mixedSpace K),
    HasStrictFDerivAt (inputChart torusFour) L (mixedBase K 18) ∧ |L.det| = 1 := by
  obtain ⟨M,hM,dM,u⟩ := torus_jac_four (F:=ℝ)
  obtain ⟨N,hN,dN,_⟩ := torus_jac_four (F:=ℂ)
  exact input_derivative _ _ u ⟨M,hM,dM⟩ ⟨N,hN,dN⟩

theorem input_five : ∃ L : (Axis 48 → mixedSpace K) →L[ℝ] (Axis 48 → mixedSpace K),
    HasStrictFDerivAt (inputChart torusFive) L (mixedBase K 48) ∧ |L.det| = 1 := by
  obtain ⟨M,hM,dM,u⟩ := torus_jac_five (F:=ℝ)
  obtain ⟨N,hN,dN,_⟩ := torus_jac_five (F:=ℂ)
  exact input_derivative _ _ u ⟨M,hM,dM⟩ ⟨N,hN,dN⟩

theorem input_lower (P : TorusFormula d m n)
    (L : (Axis d → mixedSpace K) →L[ℝ] (Axis d → mixedSpace K))
    (hL : HasStrictFDerivAt (inputChart P) L (mixedBase K d)) (hd : |L.det| = 1)
    (η : ℝ≥0) (hη : 1 < η) :
    ∃ U ∈ 𝓝 (mixedBase K d), ∀ T ⊆ U, MeasurableSet T →
      MeasurableSet (inputChart P '' T) ∧
      ((η:ℝ≥0∞)⁻¹ * volume T ≤ volume (inputChart P '' T)) ∧
      (T ∈ 𝓝 (mixedBase K d) → inputChart P '' T ∈ 𝓝 (inputChart P (mixedBase K d))) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : BorelSpace (mixedSpace K) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Axis d → mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Axis d => (volume : Measure (mixedSpace K)))
  have hm : ((η⁻¹:ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal |L.det| := by
    rw [hd,ENNReal.ofReal_one,ENNReal.coe_inv (zero_lt_one.trans hη).ne']
    have h : (1 : ℝ≥0∞) < η := by exact_mod_cast hη
    simpa using (ENNReal.inv_lt_inv.mpr h)
  obtain ⟨U,hU,hv⟩ := chart_image_ge volume _ _ _ hL η⁻¹ hm
  let A := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr
    (show LinearMap.det L.toLinearMap ≠ 0 from abs_ne_zero.mp (hd.trans_ne one_ne_zero)))).toContinuousLinearEquiv
  have he : A.toContinuousLinearMap = L :=
    ContinuousLinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply _ v
  have hA : HasStrictFDerivAt (inputChart P) A.toContinuousLinearMap (mixedBase K d) :=
    he.symm ▸ hL
  let e := hA.toOpenPartialHomeomorph (inputChart P)
  have hz : mixedBase K d ∈ e.source := hA.mem_toOpenPartialHomeomorph_source
  refine ⟨_,inter_mem hU (e.open_source.mem_nhds hz),fun T hT htm => ?_⟩
  have hsub := hT.trans inter_subset_right
  refine ⟨?_,?_,fun h => e.image_mem_nhds hz h⟩
  · change MeasurableSet (e '' T)
    rw [e.image_eq_target_inter_inv_preimage hsub]
    have hm := e.symm.continuousOn.measurable_piecewise
      (continuousOn_const (c:=mixedBase K d)) e.open_target.measurableSet
    have heq : e.target ∩ e.symm ⁻¹' T = e.target ∩ (e.target.piecewise e.symm (fun _ => mixedBase K d)) ⁻¹' T := by
      ext x
      by_cases hx : x ∈ e.target <;> simp [hx]
    rw [heq]
    exact e.open_target.measurableSet.inter (hm htm)
  rw [←ENNReal.coe_inv (zero_lt_one.trans hη).ne']
  exact hv T (hT.trans inter_subset_left)


theorem input_base (P : TorusFormula d m n)
    (hA : ∀ {R : Type} [CommRing R], P.A (0 : Fin d → R) = 1)
    (hB : ∀ {R : Type} [CommRing R], P.B (0 : Fin d → R) = 1) :
    inputChart P (mixedBase K d) = packBlock P.index 1 1 := by
  have hh {F : Type} [NontriviallyNormedField F] :
      P.chart (torusBase d) = packBlock P.index (1 : Matrix (Fin m) (Fin m) F) 1 := by
    simp [TorusFormula.chart,torusBase,
      P.den_zero,hA,hB,torusCoord]
  funext i
  apply Prod.ext
  · funext v
    change P.chart ((placeEquiv K (Axis d) (mixedBase K d)).1 v) i = (packBlock (R:=mixedSpace K) P.index 1 1 i).1 v
    rw [show (placeEquiv K (Axis d) (mixedBase K d)).1 v = torusBase d by funext j; cases j <;> rfl,hh]
    simp only [packBlock]
    cases P.index i <;> simp [Matrix.one_apply] <;> split_ifs <;> rfl
  · funext v
    change P.chart ((placeEquiv K (Axis d) (mixedBase K d)).2 v) i = (packBlock (R:=mixedSpace K) P.index 1 1 i).2 v
    rw [show (placeEquiv K (Axis d) (mixedBase K d)).2 v = torusBase d by funext j; cases j <;> rfl,hh]
    simp only [packBlock]
    cases P.index i <;> simp [Matrix.one_apply] <;> split_ifs <;> rfl


theorem input_joint (P : TorusFormula d m n)
    (hA : ∀ {R : Type} [CommRing R], P.A (0 : Fin d → R) = 1)
    (hB : ∀ {R : Type} [CommRing R], P.B (0 : Fin d → R) = 1)
    (L : (Axis d → mixedSpace K) →L[ℝ] (Axis d → mixedSpace K))
    (hL : HasStrictFDerivAt (inputChart P) L (mixedBase K d)) (hd : |L.det| = 1)
    (η : ℝ≥0) (hη : 1 < η) :
    ∃ U ∈ 𝓝 (mixedBase K d), ∀ T ⊆ U, MeasurableSet T →
      MeasurableSet (blockRows P.index '' (inputChart P '' T)) ∧
      (η:ℝ≥0∞)⁻¹ * volume T ≤ ((rowVolume K m).prod (rowVolume K n))
        (blockRows P.index '' (inputChart P '' T)) ∧
      (∀ x ∈ blockRows P.index '' (inputChart P '' T),
        (η:ℝ≥0∞)⁻¹ ≤ matrixDensity m x.1 * matrixDensity n x.2) ∧
      (T ∈ 𝓝 (mixedBase K d) → blockRows P.index '' (inputChart P '' T) ∈
        𝓝 (blockRows P.index (inputChart P (mixedBase K d)))) := by
  obtain ⟨U,hU,hu⟩ := input_lower P L hL hd η hη
  obtain ⟨V,hV,hv⟩ := pair_density_lower (K:=K) m n η (by exact_mod_cast hη)
  have hc : Continuous (blockRows (K:=K) P.index) := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro v <;>
      apply continuous_pi <;> intro i <;> apply continuous_pi <;> intro j
    · exact (continuous_apply v).comp (mixedTuple_continuous.comp
        (continuous_apply (P.index.symm (.inl (i,j)))))
    · exact (continuous_apply v).comp (mixedTuple_continuous.comp
        (continuous_apply (P.index.symm (.inr (i,j)))))
  have heq : blockRows P.index (inputChart P (mixedBase K d)) =
      (⟨fun _ => (1 : Matrix (Fin m) (Fin m) _),fun _ => (1 : Matrix (Fin n) (Fin n) _)⟩ :
        Arch m K × Arch n K) := by
    rw [input_base P hA hB,blockRows_pack]
    apply Prod.ext <;> funext v i j <;> by_cases h : i = j <;>
      simp [Matrix.one_apply,h,mixedTuple,archCompletionOfMixed]
  refine ⟨_,inter_mem hU (hc.continuousAt.comp hL.continuousAt (heq.symm ▸ hV)),fun T hT htm => ?_⟩
  obtain ⟨hm,hl,ho⟩ := hu T (hT.trans inter_subset_left) htm
  refine ⟨?_,?_,?_,?_⟩
  · rw [blockRows_image]
    exact hm.preimage (rowPack_continuous _).measurable
  · rw [blockRows_volume _ _ hm]
    exact hl
  · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact hv _ (hT ht).2
  · intro hn
    rw [blockRows_image]
    exact (rowPack_continuous _).continuousAt (by rw [rowPack_left]; exact ho hn)

end SelmerRank.HigherSiegel
