import SelmerRank.HigherArchArea

/-! A strict local upper comparison and injectivity on the same chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal
namespace SelmerRank.HigherSiegel

theorem chart_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → E) (x : E)
    (L : E →L[ℝ] E) (h : HasStrictFDerivAt f L x) (hd : L.det ≠ 0)
    (m : ℝ≥0) (hm : ENNReal.ofReal |L.det| < m) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U ∧
      ∀ T ⊆ U, μ (f '' T) ≤ m * μ T := by
  let A := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr
    (show LinearMap.det L.toLinearMap ≠ 0 from hd))).toContinuousLinearEquiv
  have he : A.toContinuousLinearMap = L :=
    ContinuousLinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply _ v
  have hA : HasStrictFDerivAt f A.toContinuousLinearMap x := he.symm ▸ h
  let e := hA.toOpenPartialHomeomorph f
  obtain ⟨U,hU,hv⟩ := chart_image_le μ f x L h m hm
  obtain ⟨V,hsub,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hU
    (e.open_source.mem_nhds hA.mem_toOpenPartialHomeomorph_source))
  exact ⟨V,ho,hx,e.injOn.mono (hsub.trans inter_subset_right),
    fun T hT => hv T (hT.trans (hsub.trans inter_subset_left))⟩

end SelmerRank.HigherSiegel
