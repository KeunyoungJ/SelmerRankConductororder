import SelmerRank.CubicLocalChange

/-! At a strict differentiability point with nonzero determinant over
a finite completion, the map agrees on a neighborhood with a global
isometry followed by an invertible linear map. The volume identity
therefore holds on every subset of that neighborhood. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3600
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Matrix Filter Metric
open scoped Classical NumberField Topology ENNReal NNReal

namespace SelmerRank.HigherWeilLocalChange
open CubicLocalChange

section Isometry
variable {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E]

theorem extend {x : E} {r : ℝ} {g : E → E}
    (hd : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, dist (g y) (g z) = dist y z)
    (hg : g '' closedBall x r = closedBall (g x) r) :
    ∃ e : E ≃ᵢ E, EqOn e g (closedBall x r) := by
  let h := fun y => if y ∈ closedBall x r then g y else g x - x + y
  have ht (y : E) : dist (g x) (g x - x + y) = dist x y := by
    rw [dist_eq_norm,dist_eq_norm,show g x - (g x - x + y) = x - y by abel]
  have hc (y z : E) (hy : y ∈ closedBall x r) (hz : z ∉ closedBall x r) :
      dist (h y) (h z) = dist y z := by
    have hz' : r < dist x z := by rw [dist_comm]; exact lt_of_not_ge hz
    have hy' : dist y x ≤ r := hy
    have hy'' : dist (g y) (g x) ≤ r := by
      change g y ∈ closedBall (g x) r
      rw [←hg]
      exact Set.mem_image_of_mem g hy
    rw [show h y = g y from ite_eq_left hy,show h z = g x - x + z from ite_eq_right hz]
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ (g x) _ (by rw [ht]; exact (hy''.trans_lt hz').ne),
      ht,max_eq_right (hy''.trans hz'.le),
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist y x z (hy'.trans_lt hz').ne,
      max_eq_right (hy'.trans hz'.le)]
  have hi : Isometry h := by
    apply Isometry.of_dist_eq
    intro y z
    by_cases hy : y ∈ closedBall x r <;> by_cases hz : z ∈ closedBall x r
    · simpa only [h,ite_eq_left hy,ite_eq_left hz] using hd y hy z hz
    · exact hc y z hy hz
    · rw [dist_comm,dist_comm y,hc z y hz hy]
    · simp only [h,ite_eq_right hy,ite_eq_right hz,dist_add_left]
  have hs : Function.Surjective h := by
    intro z
    by_cases hz : z ∈ closedBall (g x) r
    · rw [←hg] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      exact ⟨y,ite_eq_left hy⟩
    · let y := z - (g x - x)
      have he : g x - x + y = z := add_sub_cancel _ _
      have hy : y ∉ closedBall x r := by
        intro hy
        apply hz
        rw [mem_closedBall,dist_comm,←he,ht,dist_comm]
        exact hy
      exact ⟨y,(ite_eq_right hy).trans he⟩
  exact ⟨⟨Equiv.ofBijective h ⟨hi.injective,hs⟩,hi⟩,fun _ hy => ite_eq_left hy⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem isometry_preserving (e : E ≃ᵢ E) : MeasurePreserving e μ μ := by
  let C := {s : Set E | ∃ x r, s = ball x r}
  have hb : TopologicalSpace.IsTopologicalBasis C := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (s:=C)
    · rintro _ ⟨x,r,rfl⟩
      exact isOpen_ball
    · intro x s hx hs
      obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
      exact ⟨ball x r,⟨x,r,rfl⟩,mem_ball_self hr,hsub⟩
  have hg : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom C :=
    BorelSpace.measurable_eq.trans hb.borel_eq_generateFrom
  have hpi : IsPiSystem C := by
    rintro _ ⟨x,r,rfl⟩ _ ⟨y,s,rfl⟩ h
    rcases IsUltrametricDist.ball_subset_trichotomy x y r s with h'|h'|h'
    · exact ⟨x,r,inter_eq_self_of_subset_left h'⟩
    · exact ⟨y,s,inter_eq_self_of_subset_right h'⟩
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr h h').elim
  refine ⟨e.continuous.measurable,?_⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun n : ℕ => ball 0 n) hg hpi
    (Metric.iUnion_ball_nat 0) (fun n => ⟨0,n,rfl⟩) (fun n => ?_) ?_
  · rw [Measure.map_apply e.continuous.measurable measurableSet_ball,e.preimage_ball]
    exact measure_ball_lt_top.ne
  · rintro _ ⟨x,r,rfl⟩
    rw [Measure.map_apply e.continuous.measurable measurableSet_ball,e.preimage_ball]
    have ht : ball (e.symm x) r = (fun y => x - e.symm x + y) ⁻¹' ball x r := by
      ext y
      rw [mem_preimage,mem_ball,mem_ball,dist_eq_norm,dist_eq_norm,
        show x - e.symm x + y - x = y - e.symm x by abel]
    rw [ht,measure_preimage_add]

theorem isometry_mass (e : E ≃ᵢ E) (S : Set E) : μ (e '' S) = μ S := by
  have he := isometry_preserving μ e
  rw [←he.measure_preimage_emb e.toHomeomorph.measurableEmbedding (e '' S),
    Set.preimage_image_eq _ e.injective]

end Isometry

section Strict
variable {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] [CompleteSpace E]
    {F : Type} [NontriviallyNormedField F] [NormedSpace F E]

theorem isometry_near {f : E → E} {x : E} (h : HasStrictFDerivAt f (ContinuousLinearMap.id F E) x)
    {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ (r : ℝ) (e : E ≃ᵢ E), 0 < r ∧ closedBall x r ⊆ U ∧ EqOn e f (closedBall x r) := by
  obtain ⟨S,hS,hs⟩ := h.approximates_deriv_on_nhds (c:=1/2) (.inr (by norm_num))
  obtain ⟨r,hr,hsub,hf⟩ := unit_ball h (inter_mem hU hS)
  refine ⟨r,?_⟩
  have hdist (y : E) (hy : y ∈ closedBall x r) (z : E) (hz : z ∈ closedBall x r) :
      dist (f y) (f z) = dist y z := by
    by_cases he : y = z
    · simp [he]
    have hlt : dist (f y - f z) (y - z) < dist (y - z) 0 := by
      rw [dist_zero_right,dist_eq_norm]
      have ht := hs y (hsub hy).2 z (hsub hz).2
      have hp := norm_sub_pos_iff.mpr he
      simp only [ContinuousLinearMap.id_apply,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at ht
      linarith
    have hd := IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hlt.ne
    rw [max_eq_right hlt.le,dist_zero_right,dist_zero_right] at hd
    rw [dist_eq_norm,dist_eq_norm,hd]
  obtain ⟨e,he⟩ := extend hdist hf
  exact ⟨e,hr,hsub.trans inter_subset_left,he⟩

end Strict

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) {ι : Type} [Fintype ι]
local notation "F" => LocalField v
local notation "V" => ι → F

theorem near {f : (V) → (V)} {x : V} {L : (V) →L[F] (V)}
    (h : HasStrictFDerivAt f L x) (hd : L.det ≠ 0) {U : Set (V)} (hU : U ∈ 𝓝 x) :
    ∃ (r : ℝ) (e : (V) ≃ₜ (V)), 0 < r ∧ closedBall x r ⊆ U ∧ EqOn e f (closedBall x r) ∧
      ∀ S : Set (V), productHaar v ι (e '' S) =
        ENNReal.ofReal ‖L.det‖ * productHaar v ι S := by
  have hu : IsUnit (LinearMap.det L.toLinearMap) := isUnit_iff_ne_zero.mpr hd
  let e := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have he : (e : _ →L[F] _) = L :=
    ContinuousLinearMap.ext (fun u => LinearMap.equivOfIsUnitDet_apply hu u)
  let g := e.symm ∘ f
  have hg : HasStrictFDerivAt g (ContinuousLinearMap.id F _) x := by
    have hh := e.symm.toContinuousLinearMap.hasStrictFDerivAt.comp x h
    rw [←he] at hh
    simpa [g] using hh
  obtain ⟨r,b,hr,hsub,hb⟩ := isometry_near hg hU
  refine ⟨r,b.toHomeomorph.trans e.toHomeomorph,hr,hsub,?_,?_⟩
  · intro y hy
    change e (b y) = f y
    rw [hb hy]
    exact e.apply_symm_apply _
  · intro S
    change productHaar v ι ((e ∘ b) '' S) = _
    rw [Set.image_comp]
    change productHaar v ι ((e : _ →L[F] _) '' (b '' S)) = _
    rw [he,linear_mass v L hd,isometry_mass]

theorem near_image {f : (V) → (V)} {x : V} {L : (V) →L[F] (V)}
    (h : HasStrictFDerivAt f L x) (hd : L.det ≠ 0) {U : Set (V)} (hU : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U ∧ InjOn f (closedBall x r) ∧
      ContinuousOn f (closedBall x r) ∧
      (∀ S ⊆ closedBall x r, IsOpen S → IsOpen (f '' S)) ∧
      ∀ S ⊆ closedBall x r, productHaar v ι (f '' S) =
        ENNReal.ofReal ‖L.det‖ * productHaar v ι S := by
  obtain ⟨r,e,hr,hsub,he,hm⟩ := near v h hd hU
  refine ⟨r,hr,hsub,e.injective.injOn.congr he,e.continuous.continuousOn.congr he.symm,?_,?_⟩
  · intro S hS ho
    rw [←Set.EqOn.image_eq (he.mono hS)]
    exact e.isOpenMap _ ho
  · intro S hS
    rw [←Set.EqOn.image_eq (he.mono hS),hm]

end SelmerRank.HigherWeilLocalChange
