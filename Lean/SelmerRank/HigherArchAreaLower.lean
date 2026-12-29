import SelmerRank.HigherArchSharp

/-! A lower Jacobian bound on injective measurable pieces gives the
lower bound for multiplicity on their countable union. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set Topology Filter
open scoped Classical ENNReal NNReal
namespace SelmerRank.HigherSiegel
open HigherWeilFiberVolume
variable {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [TopologicalSpace Y] [T2Space Y] [OpensMeasurableSpace Y]

theorem area_ge (μ : Measure X) (ν : Measure Y) (f : X → Y)
    (S : Set X) (hS : MeasurableSet S) (hf : ContinuousOn f S) (c : ℝ≥0∞)
    (h : ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f (S ∩ U) ∧
      ∀ T ⊆ S ∩ U, MeasurableSet T → c * μ T ≤ ν (f '' T)) :
    c * μ S ≤ (∫⁻ y, count f S y ∂ν) := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp [count]
  have : Nonempty S := hne.to_subtype
  choose U ho hu hi hmeas using fun x : S => h x x.property
  obtain ⟨u,hu'⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover U ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hu ⟨x,h⟩⟩)
  let T := fun i => S ∩ disjointed (U ∘ u) i
  have hT : S = ⋃ i, T i := by
    unfold T
    rw [←Set.inter_iUnion,iUnion_disjointed]
    exact (Set.inter_eq_self_of_subset_left hu').symm
  have hd : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    (disjoint_disjointed _).mono fun _ _ => Disjoint.mono inter_subset_right inter_subset_right
  have hsub (i) : T i ⊆ S ∩ U (u i) := inter_subset_inter Subset.rfl (disjointed_subset _ i)
  have hm (i) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (ho (u j)).measurableSet) i)
  have hv (i) : MeasurableSet (f '' T i) :=
    (hm i).image_of_continuousOn_injOn (hf.mono ((hsub i).trans inter_subset_left)) ((hi _).mono (hsub i))
  rw [count_partition f S T hT hd (fun i => (hi _).mono (hsub i)), hT,measure_iUnion hd hm,
    ← ENNReal.tsum_mul_left,lintegral_tsum (fun i => (measurable_const.indicator (hv i)).aemeasurable)]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [lintegral_indicator (hv i),lintegral_const,Measure.restrict_apply_univ,one_mul]
  exact hmeas (u i) (T i) (hsub i) (hm i)

theorem sharp_area_ge (μ : Measure X) (ν : Measure Y) (f : X → Y)
    (S : Set X) (hS : MeasurableSet S) (hf : ContinuousOn f S) (J : ℝ≥0∞)
    (h : ∀ η : ℝ, 1 < η → ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f (S ∩ U) ∧
      ∀ T ⊆ S ∩ U, MeasurableSet T → J * μ T ≤ ENNReal.ofReal η ^ 5 * ν (f '' T)) :
    J * μ S ≤ (∫⁻ y, count f S y ∂ν) := by
  apply sharp_power 5
  intro η hη
  let d := ENNReal.ofReal η ^ 5
  have hd : d ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hd' : d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hs := area_ge μ ν f S hS hf (d⁻¹ * J) (fun x hx => by
    obtain ⟨U,hU,hu,hi,hm⟩ := h η hη x hx
    refine ⟨U,hU,hu,hi,fun T hT htm => ?_⟩
    rw [mul_assoc,ENNReal.inv_mul_le_iff hd hd']
    exact hm T hT htm)
  rw [mul_assoc,ENNReal.inv_mul_le_iff hd hd'] at hs
  exact hs

end SelmerRank.HigherSiegel
