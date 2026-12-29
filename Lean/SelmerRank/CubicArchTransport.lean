import SelmerRank.CubicArchVolume
import SelmerRank.QuarticArchTupleMass

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace
open scoped Classical ENNReal MatrixGroups Topology NumberField BigOperators

namespace SelmerRank.CubicArchVolume
open CubicPoint QuarticArchChart
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    (e : F ≃+* E) (he : Isometry e)

theorem coords_pair : coords e 2 ∘ pair = pair ∘ coords e 10 := by
  funext x i
  fin_cases i
  · change e.toRingHom (ternaryCubicExplicitInvariantPair.evalA x / 6^4) = _
    rw [map_div₀,map_pow,map_ofNat,ternaryCubicExplicitInvariantPair.evalA_map]
    rfl
  · change e.toRingHom (ternaryCubicExplicitInvariantPair.evalB x / 6^6) = _
    rw [map_div₀,map_pow,map_ofNat,ternaryCubicExplicitInvariantPair.evalB_map]
    rfl

theorem coords_mat (t : Fin 8 → F) : (mat t).map e.toRingHom = mat (coords e 8 t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,tangent,coords]

include he in
theorem coords_windowBox (d : ℝ) (M : Mat F) :
    cubicWindowBox d (M.map e.toRingHom) ↔ cubicWindowBox d M := by
  have h (i j : Fin 3) : (1 : Mat E) i j = e.toRingHom ((1 : Mat F) i j) := by simp [Matrix.one_apply]
  have he' (x : F) : ‖e.toRingHom x‖ = ‖x‖ := he.norm_map_of_map_zero (map_zero e) x
  simp only [cubicWindowBox,Matrix.map_apply,h,←map_one e.toRingHom,e.toRingHom.injective.eq_iff,←map_sub,he']

include he in
theorem coords_windowPair (d : ℝ) (M N : Mat F) :
    cubicWindowPair d (M.map e.toRingHom) (N.map e.toRingHom) ↔ cubicWindowPair d M N := by
  have h (A B : Mat F) : A.map e.toRingHom * B.map e.toRingHom =
      (A.map e.toRingHom * B.map e.toRingHom) 2 2 • (1 : Mat E) ↔
      A*B = (A*B) 2 2 • (1 : Mat F) := by
    rw [←Matrix.map_mul]
    have he' : ((A*B) 2 2 • (1 : Mat F)).map e.toRingHom = e.toRingHom ((A*B) 2 2) • (1 : Mat E) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [Matrix.map_apply,←he']
    exact ⟨fun h => Matrix.ext fun i j => e.injective (congrFun (congrFun h i) j),
      congrArg (fun X : Mat F => X.map e.toRingHom)⟩
  simp only [cubicWindowPair,coords_windowBox e he,h]

include he in
theorem coords_parameters (d : ℝ) :
    coords e 8 ⁻¹' parameters d = parameters d := by
  ext t
  change (∃ N, cubicWindowPair d (mat (coords e 8 t)) N) ↔ ∃ N, cubicWindowPair d (mat t) N
  rw [←coords_mat]
  constructor
  · rintro ⟨N,h⟩
    let A := N.map e.symm.toRingHom
    have hA : A.map e.toRingHom = N := by ext i j; exact e.apply_symm_apply _
    rw [←hA] at h
    exact ⟨A,(coords_windowPair e he _ _ _).mp h⟩
  · rintro ⟨N,h⟩
    exact ⟨_,(coords_windowPair e he _ _ _).mpr h⟩

theorem coords_transform (M : Mat F) (f : TernaryCubic F) :
    TernaryCubic.ofCoordinates (coords e 10 (f.transform M).coordinates) =
      (TernaryCubic.ofCoordinates (coords e 10 f.coordinates)).transform (M.map e.toRingHom) :=
  CubicSiegel.map_transform e.toRingHom M f

theorem coords_scaled (c : F) (hc : c ≠ 0) (H : Mat F) (x : Axis → F) :
    coords e 10 (coeffs (scaled c H x)) =
      coeffs (scaled (e c) (H.map e.toRingHom) (e ∘ x)) := by
  rw [scaled_coordinates c hc,scaled_coordinates (e c) ((map_ne_zero_iff _ e.injective).mpr hc)]
  apply Function.LeftInverse.injective TernaryCubic.coordinates_ofCoordinates
  have hh : (scaleMatrix c).map e.toRingHom = scaleMatrix (e c) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaleMatrix]
  have hm : TernaryCubic.ofCoordinates (coords e 10 (model (x ∘ Sum.inr)).coordinates) =
      model ((e ∘ x) ∘ Sum.inr) := by
    rw [model,TernaryCubic.coordinates_ofCoordinates]
    change TernaryCubic.ofCoordinates (fun i => e.toRingHom (cubicWeierstrassCoordinates
      (x (.inr 0)) (x (.inr 1)) i)) = _
    rw [cubicSection_map]
    rfl
  rw [coords_transform,coords_transform,coords_transform,coords_mat,hh,hm,TernaryCubic.ofCoordinates_coordinates]
  rfl

include he in
theorem coords_region (c : F) (hc : c ≠ 0) (H : Mat F) (d : ℝ) (S : Set (Fin 2 → E)) :
    coords e 10 ⁻¹' region (e c) (H.map e.toRingHom) (parameters d) S =
      region c H (parameters d) (coords e 2 ⁻¹' S) := by
  ext z
  have h (x : Axis → F) : (e ∘ x) ∈ rectangle (parameters d) S ↔
      x ∈ rectangle (parameters d) (coords e 2 ⁻¹' S) := by
    change coords e 8 (x ∘ Sum.inl) ∈ parameters d ∧ _ ↔ _
    rw [←Set.mem_preimage,coords_parameters e he]
    rfl
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,heq⟩
    let y := e.symm ∘ x
    have hy : e ∘ y = x := funext fun i => e.apply_symm_apply _
    rw [←hy] at hx heq
    refine ⟨_,⟨y,(h y).mp hx,rfl⟩,(coords_bijective e 10).1 ?_⟩
    rw [coords_scaled e c hc]
    exact heq
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨e ∘ x,(h x).mpr hx,rfl⟩,(coords_scaled e c hc H x).symm⟩

variable [MeasurableSpace F] [BorelSpace F] [ProperSpace F]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    (μ : Measure F) [μ.IsAddHaarMeasure]

include he in
theorem coords_factor (n : ℕ) (d : ℝ) :
    factor (μ.map e) n (parameters d) = factor μ n (parameters d) := by
  have h : density n ∘ coords e 8 = density n := by
    funext x
    have ha : (mat (coords e 8 x)).det = e ((mat x).det) := by
      rw [←coords_mat]
      exact (e.toRingHom.map_det _).symm
    have hh : (36:E) * (mat (coords e 8 x)).det⁻¹ ^ 3 = e ((36:F) * (mat x).det⁻¹ ^ 3) := by
      rw [ha,map_mul,map_pow,map_inv₀,map_ofNat]
    simp only [density,Function.comp_apply,hh,he.norm_map_of_map_zero (map_zero e)]
  rw [factor,factor,←coords_vector e he μ 8,
    setLIntegral_map (parameters_compact d).isClosed.measurableSet (density_measurable _)
      (coords_continuous e he 8).measurable,coords_parameters e he]
  exact congrArg (fun f => ∫⁻ x in parameters d, f x ∂vector μ 8) h

include he in
theorem coords_projection (c : F) (hc : c ≠ 0) (H : Mat F) (d : ℝ) (n : ℕ)
    (S : Set (Fin 2 → E)) (hs : MeasurableSet S)
    (h : MeasurableSet (region (e c) (H.map e.toRingHom) (parameters d) S) ∧
      Measure.map pair ((vector (μ.map e) 10).restrict (region (e c) (H.map e.toRingHom) (parameters d) S)) =
        factor (μ.map e) n (parameters d) • (vector (μ.map e) 2).restrict S) :
    MeasurableSet (region c H (parameters d) (coords e 2 ⁻¹' S)) ∧
      Measure.map pair ((vector μ 10).restrict (region c H (parameters d) (coords e 2 ⁻¹' S))) =
        factor μ n (parameters d) • (vector μ 2).restrict (coords e 2 ⁻¹' S) := by
  have h2 := (coords_continuous e he 2).measurable
  have h10 := (coords_continuous e he 10).measurable
  rw [←coords_region e he c hc H d S]
  refine ⟨h.1.preimage h10,?_⟩
  apply ((coords_continuous e he 2).measurableEmbedding (coords_bijective e 2).1).map_injective
  rw [Measure.map_map h2 pair_continuous.measurable,coords_pair,
    ←Measure.map_map pair_continuous.measurable h10,←Measure.restrict_map h10 h.1,
    coords_vector e he μ 10,h.2,Measure.map_smul _ h2.aemeasurable,←Measure.restrict_map h2 hs,
    coords_vector e he μ 2,coords_factor e he]

end SelmerRank.CubicArchVolume
