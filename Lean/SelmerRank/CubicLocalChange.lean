import SelmerRank.QuarticLocalChartMeasureFormula
import SelmerRank.CubicArchVolume
import SelmerRank.CubicWeightPlace
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Order.Preorder.Finite

/-!
Finite-place change of variables for the cubic charts in ar193 and ar194.

Normalize additive Haar on the valuation ring. The scalar factor follows
from exact residue masses. The linear proof uses transvections and diagonal
matrices as in Mathlib's real determinant formula. After composition with the
inverse derivative, the ultrametric inequality and local surjectivity give
an exact ball image. Compact open covers and the clopen generating family
then give the formula for arbitrary Borel subsets of an injective piece.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option Elab.async false
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Matrix Filter Metric
open scoped Classical NumberField Topology ENNReal NNReal

namespace SelmerRank.CubicLocalChange
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem norm_integral (a : LocalIntegers v) (ha : a ≠ 0) :
    ‖(a : LocalField v)‖ = 1 / primeNorm v ^ localNatOrder v a := by
  rw [FinitePlace.norm_def v,WithZeroMulInt.toNNReal_neg_apply _
    (show Valued.v (a : LocalField v) ≠ 0 from
      (localValuation v).ne_zero_iff.mpr (fun h => ha (Subtype.ext h)))]
  rw [show Valued.v (a : LocalField v) = _ from localNatOrder_val v a ha]
  simp [residueThreshold,primeNorm,one_div]

theorem integral_image (a : LocalIntegers v) (ha : a ≠ 0) :
    ((a : LocalField v) * ·) '' (LocalIntegers v : Set (LocalField v)) =
      (fun x : LocalIntegers v => (x : LocalField v)) ''
        (localResidueIdeal v (localNatOrder v a) : Set (LocalIntegers v)) := by
  have ha' : (a : LocalField v) ≠ 0 := fun h => ha (Subtype.ext h)
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨a * ⟨x,hx⟩,?_,rfl⟩
    rw [SetLike.mem_coe,mem_localResidueIdeal,←localNatOrder_val v a ha]
    change localValuation v ((a : LocalField v) * x) ≤ _
    rw [map_mul]
    exact mul_le_of_le_one_right' hx
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(x : LocalField v) / a,?_,mul_div_cancel₀ _ ha'⟩
    change localValuation v ((x : LocalField v) / a) ≤ 1
    rw [map_div₀,div_le_iff₀ (pos_iff_ne_zero.mpr ((localValuation v).ne_zero_iff.mpr ha')),one_mul,
      localNatOrder_val v a ha]
    exact hx

theorem integral_scaling (a : LocalIntegers v) (ha : a ≠ 0) (S : Set (LocalField v)) :
    localFieldHaar v (((a : LocalField v) * ·) '' S) =
      ENNReal.ofReal ‖(a : LocalField v)‖ * localFieldHaar v S := by
  have ha' : (a : LocalField v) ≠ 0 := fun h => ha (Subtype.ext h)
  let f := AddMonoidHom.mulLeft (a : LocalField v)
  have hf : Topology.IsOpenEmbedding f := (Homeomorph.mulLeft₀ _ ha').isOpenEmbedding
  let μ := (localFieldHaar v).comap f
  let : μ.IsAddHaarMeasure := Measure.IsAddHaarMeasure.comap (mH:=ContinuousAdd.measurableAdd) _ hf
  have hc : μ (localRingPositiveCompacts v : Set (LocalField v)) = ENNReal.ofReal ‖(a : LocalField v)‖ := by
    rw [show μ = (localFieldHaar v).comap f from rfl,hf.measurableEmbedding.comap_apply]
    change localFieldHaar v (((a : LocalField v) * ·) '' (LocalIntegers v : Set (LocalField v))) = _
    have hi : MeasurableEmbedding (fun x : LocalIntegers v => (x : LocalField v)) :=
      (show Topology.IsOpenEmbedding (fun x : LocalIntegers v => (x : LocalField v)) from
        (localRing_isOpen v).isOpenEmbedding_subtypeVal).measurableEmbedding
    rw [integral_image v a ha,←hi.comap_apply,localFieldHaar_comap,norm_integral v a ha,
      ←localResidueIdeal_mass,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h := Measure.addHaarMeasure_unique μ (localRingPositiveCompacts v)
  rw [hc] at h
  change localFieldHaar v (f '' S) = _
  rw [←hf.measurableEmbedding.comap_apply]
  exact congrArg (fun ν : Measure (LocalField v) => ν S) h

theorem scalar_scaling (a : LocalField v) (ha : a ≠ 0) (S : Set (LocalField v)) :
    localFieldHaar v ((a * ·) '' S) = ENNReal.ofReal ‖a‖ * localFieldHaar v S := by
  by_cases h : localValuation v a ≤ 1
  · exact integral_scaling v ⟨a,h⟩ (fun h => ha (congrArg Subtype.val h)) S
  have h' : localValuation v a⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  have he : localFieldHaar v ((a⁻¹ * ·) '' ((a * ·) '' S)) =
      ENNReal.ofReal ‖a⁻¹‖ * localFieldHaar v ((a * ·) '' S) :=
    integral_scaling v ⟨a⁻¹,h'⟩ (fun h => inv_ne_zero ha (congrArg Subtype.val h)) _
  rw [Set.image_image,show (fun x => a⁻¹ * (a * x)) = id from funext (inv_mul_cancel_left₀ ha),
    Set.image_id] at he
  rw [he,←mul_assoc,←ENNReal.ofReal_mul (norm_nonneg _),←norm_mul,mul_inv_cancel₀ ha,
    norm_one,ENNReal.ofReal_one,one_mul]

variable {ι : Type} [Fintype ι]

abbrev productHaar (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => localFieldHaar v)

theorem diagonal_map (D : ι → LocalField v) (hd : (diagonal D).det ≠ 0) :
    ENNReal.ofReal ‖(diagonal D).det‖ • Measure.map (toLin' (diagonal D)) (productHaar v ι) =
      productHaar v ι := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hi (i : ι) : D i ≠ 0 := by
    rw [Matrix.det_diagonal] at hd
    exact Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _)
  have h (i : ι) : ENNReal.ofReal ‖D i‖ * localFieldHaar v ((D i * ·) ⁻¹' s i) =
      localFieldHaar v (s i) := by
    rw [←scalar_scaling _ _ (hi i),Set.image_preimage_eq _
      (show Function.Surjective (D i * ·) from (Homeomorph.mulLeft₀ _ (hi i)).surjective)]
  have he : toLin' (diagonal D) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => (D i * ·) ⁻¹' s i) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,diagonal_toLin',LinearMap.pi_apply,LinearMap.smul_apply,
      smul_eq_mul,LinearMap.coe_proj]
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (LinearMap.continuous_on_pi _).measurable
    (MeasurableSet.univ_pi hs),he,Measure.pi_pi,det_diagonal,norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),←Finset.prod_mul_distrib]
  simp only [h]

/-- Integrate first in the translated coordinate, as in the real transvection lemma. -/
theorem shear_map (t : TransvectionStruct ι (LocalField v)) :
    Measure.map (toLin' t.toMatrix) (productHaar v ι) = productHaar v ι := by
  have ht : Measurable (toLin' t.toMatrix) := (LinearMap.continuous_on_pi _).measurable
  refine (Measure.pi_eq fun s hs => ?_).symm
  have h : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  simp_rw [←Measure.pi_pi,←lintegral_indicator_one h]
  rw [lintegral_map (measurable_one.indicator h) ht]
  refine lintegral_eq_of_lmarginal_eq {t.i} ((measurable_one.indicator h).comp ht)
    (measurable_one.indicator h) ?_
  simp_rw [lmarginal_singleton]
  ext x
  cases t with
  | mk i j hij c =>
    simp [transvection,single_mulVec,hij.symm,←Function.update_add,
      lintegral_add_right_eq_self fun y => indicator (univ.pi s) 1 (Function.update x i y)]

theorem matrix_map (M : Matrix ι ι (LocalField v)) (hM : M.det ≠ 0) :
    Measure.map (toLin' M) (productHaar v ι) = ENNReal.ofReal ‖M.det⁻¹‖ • productHaar v ι := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    conv_rhs => rw [←diagonal_map v D hD]
    rw [smul_smul,←ENNReal.ofReal_mul (norm_nonneg _),←norm_mul,inv_mul_cancel₀ hD,
      norm_one,ENNReal.ofReal_one,one_smul]
  · intro t
    rw [shear_map,TransvectionStruct.det,inv_one,norm_one,ENNReal.ofReal_one,one_smul]
  · intro A B _ _ hA hB
    have ha := (LinearMap.continuous_on_pi (toLin' A)).measurable
    have hb := (LinearMap.continuous_on_pi (toLin' B)).measurable
    rw [toLin'_mul,det_mul,LinearMap.coe_comp,←Measure.map_map ha hb,hB,Measure.map_smul _
      ha.aemeasurable,hA,smul_smul,←ENNReal.ofReal_mul (norm_nonneg _),←norm_mul,mul_comm,mul_inv]

theorem linear_mass (L : (ι → LocalField v) →L[LocalField v] (ι → LocalField v))
    (hd : L.det ≠ 0) (S : Set (ι → LocalField v)) :
    productHaar v ι (L '' S) = ENNReal.ofReal ‖L.det‖ * productHaar v ι S := by
  have he : MeasurableEmbedding L := L.continuous.measurableEmbedding (by
    have h : IsUnit (LinearMap.det L.toLinearMap) := isUnit_iff_ne_zero.mpr hd
    intro x y hxy
    apply (LinearMap.equivOfIsUnitDet h).injective
    rw [LinearMap.equivOfIsUnitDet_apply,LinearMap.equivOfIsUnitDet_apply]
    exact hxy)
  have hm : Measure.map L (productHaar v ι) = ENNReal.ofReal ‖L.det⁻¹‖ • productHaar v ι := by
    have h := matrix_map v (LinearMap.toMatrix' L.toLinearMap) (by rw [LinearMap.det_toMatrix']; exact hd)
    rw [LinearMap.det_toMatrix',toLin'_toMatrix'] at h
    exact h
  have h := he.map_apply (productHaar v ι) (L '' S)
  rw [Set.preimage_image_eq _ he.injective,hm,Measure.smul_apply,smul_eq_mul] at h
  rw [←h,←mul_assoc,←ENNReal.ofReal_mul (norm_nonneg _),←norm_mul,mul_inv_cancel₀ hd,
    norm_one,ENNReal.ofReal_one,one_mul]

section Balls

variable {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] [CompleteSpace E]
    {F : Type} [NontriviallyNormedField F] [NormedSpace F E]

theorem unit_ball {f : E → E} {x : E} (h : HasStrictFDerivAt f (ContinuousLinearMap.id F E) x)
    {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U ∧ f '' closedBall x r = closedBall (f x) r := by
  obtain ⟨S,hS,hs⟩ := h.approximates_deriv_on_nhds (c:=1/2) (.inr (by norm_num))
  have hi (y : E) (hy : y ∈ S) : dist (f y) (f x) = dist y x := by
    by_cases he : y = x
    · simp [he]
    have hlt : dist (f y - f x) (y - x) < dist (y - x) 0 := by
      rw [dist_zero_right,dist_eq_norm]
      have ht := hs y hy x (mem_of_mem_nhds hS)
      have hp := norm_sub_pos_iff.mpr he
      simp only [ContinuousLinearMap.id_apply,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at ht
      linarith
    have hd := IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hlt.ne
    rw [max_eq_right hlt.le,dist_zero_right,dist_zero_right] at hd
    rw [dist_eq_norm,dist_eq_norm,hd]
  have hm : f '' S ∈ 𝓝 (f x) := by
    rw [←h.map_nhds_eq_of_surj (by exact LinearMap.range_id)]
    exact image_mem_map hS
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hS)
  obtain ⟨t,ht,himg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  have hb : closedBall x (min r t) ⊆ U ∩ S := (closedBall_subset_closedBall (min_le_left _ _)).trans hsub
  refine ⟨min r t,lt_min hr ht,hb.trans inter_subset_left,?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_closedBall,hi z (hb hz).2]
    exact hz
  · intro hy
    obtain ⟨z,hz,rfl⟩ := himg (closedBall_subset_closedBall (min_le_right _ _) hy)
    exact ⟨z,by rw [mem_closedBall,←hi z hz]; exact hy,rfl⟩

end Balls

theorem ball_mass {f : (ι → LocalField v) → (ι → LocalField v)} {x : ι → LocalField v}
    {L : (ι → LocalField v) →L[LocalField v] (ι → LocalField v)}
    (h : HasStrictFDerivAt f L x) (hd : L.det ≠ 0) {U : Set (ι → LocalField v)} (hU : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U ∧
      productHaar v ι (f '' closedBall x r) = ENNReal.ofReal ‖L.det‖ * productHaar v ι (closedBall x r) := by
  have hu : IsUnit (LinearMap.det L.toLinearMap) := isUnit_iff_ne_zero.mpr hd
  let e := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have he : (e : _ →L[LocalField v] _) = L :=
    ContinuousLinearMap.ext (fun u => LinearMap.equivOfIsUnitDet_apply hu u)
  let g := e.symm ∘ f
  have hg : HasStrictFDerivAt g (ContinuousLinearMap.id (LocalField v) _) x := by
    have hh := e.symm.toContinuousLinearMap.hasStrictFDerivAt.comp x h
    rw [←he] at hh
    simpa [g] using hh
  obtain ⟨r,hr,hsub,hball⟩ := unit_ball hg hU
  refine ⟨r,hr,hsub,?_⟩
  have hfg : f = L ∘ g := by
    funext z
    rw [←he]
    exact (e.apply_symm_apply _).symm
  have htranslate : closedBall (g x) r = (fun z => x - g x + z) ⁻¹' closedBall x r := by
    ext z
    rw [mem_preimage,mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm,
      show x - g x + z - x = z - g x by abel]
  rw [hfg,Set.image_comp,linear_mass v L hd,hball,htranslate,measure_preimage_add]

section Cover

variable {E : Type} [MetricSpace E] [IsUltrametricDist E]

/-- Among any finite covering family of ultrametric balls, distinct maximal
members are disjoint. This permits summation without altering the pieces. -/
theorem ball_cover {U : Set E} (hc : IsCompact U) (P : Set E → Prop)
    (h : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U ∧ P (closedBall x r)) :
    ∃ T : Finset (Set E), U = ⋃ S ∈ T, S ∧ (T : Set (Set E)).PairwiseDisjoint id ∧
      ∀ S ∈ T, S ⊆ U ∧ IsClopen S ∧ P S := by
  choose! r hr hs hp using h
  let B (x : E) := closedBall x (r x)
  obtain ⟨t,ht,htf,htc⟩ := hc.elim_finite_subcover_image (c:=B) (b:=U)
    (fun x hx => IsUltrametricDist.isOpen_closedBall x (hr x hx).ne')
    (fun x hx => Set.mem_iUnion₂.mpr ⟨x,hx,mem_closedBall_self (hr x hx).le⟩)
  let V := htf.toFinset.image B
  let T := V.filter (fun S => Maximal (· ∈ V) S)
  have hV {S : Set E} (hS : S ∈ V) : ∃ x ∈ U, B x = S := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨x,ht (htf.mem_toFinset.mp hx),rfl⟩
  have hT {S : Set E} (hS : S ∈ T) := (Finset.mem_filter.mp hS).2
  have hprop (S) (hS : S ∈ T) : S ⊆ U ∧ IsClopen S ∧ P S := by
    obtain ⟨x,hx,rfl⟩ := hV (hT hS).1
    exact ⟨hs x hx,IsUltrametricDist.isClopen_closedBall x (hr x hx).ne',hp x hx⟩
  refine ⟨T,Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun S hS => (hprop S hS).1),?_,hprop⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (htc hx)
    obtain ⟨S,hyS,hS⟩ := V.exists_le_maximal (Finset.mem_image_of_mem B (htf.mem_toFinset.mpr hy))
    exact Set.mem_iUnion₂.mpr ⟨S,Finset.mem_filter.mpr ⟨hS.1,hS⟩,hyS hxy⟩
  · intro S hS D hD hne
    obtain ⟨x,_,rfl⟩ := hV (hT hS).1
    obtain ⟨y,_,rfl⟩ := hV (hT hD).1
    rcases IsUltrametricDist.closedBall_subset_trichotomy x y (r x) (r y) with h|h|h
    · exact (hne ((maximal_subset_iff.mp (hT hS)).2 (hT hD).1 h)).elim
    · exact (hne ((maximal_subset_iff.mp (hT hD)).2 (hT hS).1 h).symm).elim
    · exact h

end Cover

/-- The local determinant formula on a compact open domain. -/
theorem compact_open_mass {f : (ι → LocalField v) → (ι → LocalField v)} {U : Set (ι → LocalField v)}
    {d : ℝ} (ho : IsOpen U) (hc : IsCompact U) (hi : InjOn f U) (hd : 0 < d)
    (hf : ∀ x ∈ U, ∃ L : (ι → LocalField v) →L[LocalField v] (ι → LocalField v),
      HasStrictFDerivAt f L x ∧ ‖L.det‖ = d) :
    productHaar v ι (f '' U) = ENNReal.ofReal d * productHaar v ι U := by
  let μ := productHaar v ι
  have cont : ContinuousOn f U := fun x hx =>
    (hf x hx).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨T,hT,hdis,hprop⟩ := ball_cover hc (fun S => μ (f '' S) = ENNReal.ofReal d * μ S) (by
    intro x hx
    obtain ⟨L,hL,hdet⟩ := hf x hx
    rw [←hdet]
    exact ball_mass v hL (norm_pos_iff.mp (hdet.symm ▸ hd)) (ho.mem_nhds hx))
  have hm (S : Set (ι → LocalField v)) (hS : S ∈ T) : MeasurableSet S :=
    (hprop S hS).2.1.isOpen.measurableSet
  have hmi (S : Set (ι → LocalField v)) (hS : S ∈ T) : MeasurableSet (f '' S) :=
    (hm S hS).image_of_continuousOn_injOn (cont.mono (hprop S hS).1) (hi.mono (hprop S hS).1)
  have hdi : (T : Set (Set (ι → LocalField v))).PairwiseDisjoint (fun S => f '' S) := by
    intro S hS D hD hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have he' := hi ((hprop D hD).1 hy) ((hprop S hS).1 hx) he
    exact Set.disjoint_left.mp (hdis hS hD hne) hx (he' ▸ hy)
  have hdis' : (T : Set (Set (ι → LocalField v))).PairwiseDisjoint (fun S => S) := hdis
  rw [hT,Set.image_iUnion₂,measure_biUnion_finset hdi hmi,measure_biUnion_finset hdis' hm,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun S hS => (hprop S hS).2.2)

/-- Extend the compact open formula to Borel cuts by a generating π-system.
No global regularity outside the given domain is needed. -/
theorem image_measure {f : (ι → LocalField v) → (ι → LocalField v)} {U : Set (ι → LocalField v)}
    {d : ℝ} (ho : IsOpen U) (hc : IsCompact U) (hi : InjOn f U) (hd : 0 < d)
    (hf : ∀ x ∈ U, ∃ L : (ι → LocalField v) →L[LocalField v] (ι → LocalField v),
      HasStrictFDerivAt f L x ∧ ‖L.det‖ = d) :
    (productHaar v ι).restrict (f '' U) =
      ENNReal.ofReal d • Measure.map f ((productHaar v ι).restrict U) := by
  have cont : ContinuousOn f U := fun x hx =>
    (hf x hx).choose_spec.1.continuousAt.continuousWithinAt
  let C := {s : Set (ι → LocalField v) | IsClopen s}
  have hb : TopologicalSpace.IsTopologicalBasis C := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (s:=C) (fun _ hs => IsClopen.isOpen hs)
    intro x s hx hs
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
    exact ⟨ball x r,IsUltrametricDist.isClopen_ball x r,mem_ball_self hr,hsub⟩
  have hg : (inferInstance : MeasurableSpace (ι → LocalField v)) = MeasurableSpace.generateFrom C :=
    BorelSpace.measurable_eq.trans hb.borel_eq_generateFrom
  have hpi : IsPiSystem C := fun _ hS _ hT _ => IsClopen.inter hS hT
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ) hg hpi
    (Set.eq_univ_of_forall fun _ => Set.mem_iUnion.mpr ⟨0,trivial⟩)
    (fun _ => isClopen_univ) (fun _ => ?_) ?_
  · rw [Measure.restrict_apply_univ]
    exact (hc.image_of_continuousOn cont).measure_lt_top.ne
  intro T hT
  change IsClopen T at hT
  have hclosed : IsCompact (U ∩ f ⁻¹' T) := by
    have h := hc.diff (cont.isOpen_inter_preimage ho hT.isClosed.isOpen_compl)
    rw [show U ∩ f ⁻¹' T = U \ (U ∩ f ⁻¹' Tᶜ) by ext x; simp]
    exact h
  have hopen := cont.isOpen_inter_preimage ho hT.isOpen
  have hm := compact_open_mass v hopen hclosed (hi.mono Set.inter_subset_left) hd
    (fun x hx => hf x hx.1)
  rw [Set.image_inter_preimage] at hm
  rw [Measure.restrict_apply hT.isOpen.measurableSet,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply_of_aemeasurable (cont.aemeasurable ho.measurableSet) hT.isOpen.measurableSet,
    Measure.restrict_apply' ho.measurableSet,Set.inter_comm,Set.inter_comm (f ⁻¹' T)]
  exact hm

theorem change_of_variables {f : (ι → LocalField v) → (ι → LocalField v)} {U : Set (ι → LocalField v)}
    {d : ℝ} (ho : IsOpen U) (hc : IsCompact U) (hi : InjOn f U) (hd : 0 < d)
    (hf : ∀ x ∈ U, ∃ L : (ι → LocalField v) →L[LocalField v] (ι → LocalField v),
      HasStrictFDerivAt f L x ∧ ‖L.det‖ = d)
    {A : Set (ι → LocalField v)} (hA : A ⊆ U) (hm : MeasurableSet A) :
    productHaar v ι (f '' A) = ENNReal.ofReal d * productHaar v ι A := by
  have cont : ContinuousOn f U := fun x hx =>
    (hf x hx).choose_spec.1.continuousAt.continuousWithinAt
  have him := hm.image_of_continuousOn_injOn (cont.mono hA) (hi.mono hA)
  have he : f ⁻¹' (f '' A) ∩ U = A := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      exact hi (hA hy) hx he ▸ hy
    · exact fun hx => ⟨Set.mem_image_of_mem f hx,hA hx⟩
  have h := congrArg (fun μ : Measure (ι → LocalField v) => μ (f '' A))
    (image_measure v ho hc hi hd hf)
  rw [Measure.restrict_apply him,Set.inter_eq_self_of_subset_left (Set.image_mono hA),
    Measure.smul_apply,smul_eq_mul,Measure.map_apply_of_aemeasurable
    (cont.aemeasurable ho.measurableSet) him,Measure.restrict_apply' ho.measurableSet,he] at h
  exact h

/-- The earlier two- and five-coordinate input follows from the same proof. -/
theorem igusa : IgusaLocalChangeOfVariablesInput K := by
  intro w ι _ _ f U d ho hc hi hd hf A hA hm
  exact change_of_variables w ho hc hi hd (fun x hx => (hf x hx).2) hA hm

open CubicArchVolume

theorem rectangle_mass (D : Set (Fin 8 → LocalField v)) (S : Set (Fin 2 → LocalField v)) :
    productHaar v Axis (rectangle D S) = localFieldVectorHaar v 8 D * localFieldVectorHaar v 2 S := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Axis => LocalField v)
  have he : MeasurePreserving e (productHaar v Axis)
      ((localFieldVectorHaar v 8).prod (localFieldVectorHaar v 2)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Axis => localFieldHaar v)
  exact (he.measure_preimage_emb e.measurableEmbedding (D ×ˢ S)).trans (Measure.prod_prod D S)

theorem region_mass (c : LocalField v) (hc : c ≠ 0)
    (H : Mat (LocalField v)) (hH : H.det ≠ 0)
    {D : Set (Fin 8 → LocalField v)} {S : Set (Fin 2 → LocalField v)}
    (hoD : IsOpen D) (hcD : IsCompact D) (hoS : IsOpen S) (hcS : IsCompact S)
    (hd : ∀ t ∈ D, ‖(mat t).det‖ = 1)
    (hi : InjOn (scaled c H) (rectangle D S))
    {T : Set (Fin 2 → LocalField v)} (hT : T ⊆ S) (hm : MeasurableSet T) :
    localFieldVectorHaar v 10 (region c H D T) =
      ENNReal.ofReal ‖(36 : LocalField v)‖ * localFieldVectorHaar v 8 D * localFieldVectorHaar v 2 T := by
  let e := Homeomorph.sumPiEquivProdPi (Fin 8) (Fin 2) (fun _ => LocalField v)
  have ho : IsOpen (rectangle D S) := (hoD.prod hoS).preimage e.continuous
  have hk : IsCompact (rectangle D S) := e.isCompact_preimage.mpr (hcD.prod hcS)
  have hsub : rectangle D T ⊆ rectangle D S := fun _ hx => ⟨hx.1,hT hx.2⟩
  have hp : 0 < ‖(36 : LocalField v)‖ := norm_pos_iff.mpr (by norm_num)
  have h := change_of_variables v ho hk hi hp (by
    intro x hx
    have hn : ‖den x‖ = 1 := hd _ hx.1
    obtain ⟨L,hL,hdet⟩ := scaled_jacobian c hc H hH x (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
    refine ⟨L,hL,?_⟩
    rw [hdet,norm_mul,norm_pow,norm_inv,hn,inv_one,one_pow,mul_one])
    hsub (rectangle_measurable hoD.measurableSet hm)
  change QuarticArchChart.vector (localFieldHaar v) 10 (coeffs '' _) = _
  rw [coeffs_mass]
  change productHaar v Axis _ = _
  rw [h,rectangle_mass,mul_assoc]

section Projection

variable {v : FinitePrime K} {c : LocalField v} {H : Mat (LocalField v)}
    {D : Set (Fin 8 → LocalField v)} {S : Set (Fin 2 → LocalField v)}

structure Piece (v : FinitePrime K) (c : LocalField v) (H : Mat (LocalField v))
    (D : Set (Fin 8 → LocalField v)) (S : Set (Fin 2 → LocalField v)) : Prop where
  scale : c ≠ 0
  det : H.det ≠ 0
  openD : IsOpen D
  compactD : IsCompact D
  openS : IsOpen S
  compactS : IsCompact S
  unit : ∀ t ∈ D, ‖(mat t).det‖ = 1
  inj : InjOn (scaled c H) (rectangle D S)

def vectorPair (v : FinitePrime K) (x : Fin 10 → LocalIntegers v) :=
  pair (fun i => (x i : LocalField v))

def integralRegion (v : FinitePrime K) (c : LocalField v) (H : Mat (LocalField v))
    (D : Set (Fin 8 → LocalField v)) (S : Set (Fin 2 → LocalField v)) :=
  (fun x : Fin 10 → LocalIntegers v => fun i => (x i : LocalField v)) ⁻¹' region c H D S

namespace Piece

variable (h : Piece v c H D S)
include h

theorem nonzero (t : Fin 8 → LocalField v) (ht : t ∈ D) : (mat t).det ≠ 0 :=
  norm_ne_zero_iff.mp ((h.unit t ht).trans_ne one_ne_zero)

theorem compact_region : IsCompact (region c H D S) := by
  let e := Homeomorph.sumPiEquivProdPi (Fin 8) (Fin 2) (fun _ => LocalField v)
  have hk : IsCompact (rectangle D S) := e.isCompact_preimage.mpr (h.compactD.prod h.compactS)
  have hcont : ContinuousOn (scaled c H) (rectangle D S) := fun x hx =>
    (scaled_jacobian c h.scale H h.det x (h.nonzero _ hx.1)).choose_spec.1.continuousAt.continuousWithinAt
  exact (hk.image_of_continuousOn hcont).image (by unfold coeffs; fun_prop)

theorem projection (hInv : FisherCubicDiscriminantInvariant v) :
    Measure.map pair ((localFieldVectorHaar v 10).restrict (region c H D S)) =
      (ENNReal.ofReal ‖(36 : LocalField v)‖ * localFieldVectorHaar v 8 D) •
        (localFieldVectorHaar v 2).restrict S := by
  have he : factor (localFieldHaar v) 1 D =
      ENNReal.ofReal ‖(36 : LocalField v)‖ * localFieldVectorHaar v 8 D := by
    rw [factor,setLIntegral_congr_fun h.openD.measurableSet
      (g:=fun _ => ENNReal.ofReal ‖(36 : LocalField v)‖) (by
        intro t ht
        rw [density,norm_mul,norm_pow,norm_inv,h.unit t ht,inv_one,one_pow,mul_one,pow_one]),
      setLIntegral_const]
    rfl
  rw [←he]
  refine projection_of_mass (localFieldHaar v) v hInv 1 c h.scale H h.det
    h.openS.measurableSet h.nonzero ?_
  intro T hm hT
  rw [he]
  exact region_mass v c h.scale H h.det h.openD h.compactD h.openS h.compactS h.unit h.inj hT hm

theorem integral_map (hInv : FisherCubicDiscriminantInvariant v)
    (hi : ∀ y ∈ region c H D S, ∀ i, y i ∈ LocalIntegers v) :
    Measure.map (vectorPair v) ((localVectorHaar v 10).restrict (integralRegion v c H D S)) =
      (ENNReal.ofReal ‖(36 : LocalField v)‖ * localFieldVectorHaar v 8 D) •
        (localFieldVectorHaar v 2).restrict S := by
  have hv : Measurable (vectorPair v) := pair_continuous.measurable.comp
    (show Measurable (fun x : Fin 10 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)
  rw [←h.projection hInv]
  ext A hA
  have hp := pair_continuous (F:=LocalField v) |>.measurable
  rw [Measure.map_apply hv hA,Measure.map_apply hp hA,Measure.restrict_apply (hA.preimage hv),
    Measure.restrict_apply (hA.preimage hp)]
  exact localFieldVectorHaar_integral v 10 _ ((hA.preimage hp).inter h.compact_region.isClosed.measurableSet)
    (fun x hx => hi x hx.2)

theorem weighted_map (hInv : FisherCubicDiscriminantInvariant v)
    (hi : ∀ y ∈ region c H D S, ∀ i, y i ∈ LocalIntegers v)
    (a : IntegralContent K) (w : ℝ)
    (hw : ∀ x ∈ integralRegion v c H D S, cubicVectorPlaceWeight v a x = w) :
    Measure.map (vectorPair v)
      (((localVectorHaar v 10).restrict (integralRegion v c H D S)).withDensity
        (fun x => ENNReal.ofReal (cubicVectorPlaceWeight v a x))) =
      (ENNReal.ofReal w * ENNReal.ofReal ‖(36 : LocalField v)‖ * localFieldVectorHaar v 8 D) •
        (localFieldVectorHaar v 2).restrict S := by
  have hm : MeasurableSet (integralRegion v c H D S) :=
    h.compact_region.isClosed.measurableSet.preimage
      (show Measurable (fun x : Fin 10 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)
  have hv : Measurable (vectorPair v) := pair_continuous.measurable.comp
    (show Measurable (fun x : Fin 10 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)
  have hcon : (fun x => ENNReal.ofReal (cubicVectorPlaceWeight v a x)) =ᵐ[
      (localVectorHaar v 10).restrict (integralRegion v c H D S)] (fun _ => ENNReal.ofReal w) :=
    (ae_restrict_mem hm).mono (fun x hx => congrArg ENNReal.ofReal (hw x hx))
  rw [withDensity_congr_ae hcon,withDensity_const,Measure.map_smul _ hv.aemeasurable,
    h.integral_map hInv hi,smul_smul,mul_assoc]

end Piece

/-- Compact open coordinates of an injective chart can be chosen inside any
prescribed neighborhood, including an integral or residue restriction. -/
theorem exists_piece (x : Axis → LocalField v) (hc : c ≠ 0) (hH : H.det ≠ 0)
    (hd : ‖den x‖ = 1) {U : Set (Axis → LocalField v)} (hU : U ∈ 𝓝 x) :
    ∃ D S, x ∈ rectangle D S ∧ rectangle D S ⊆ U ∧ Piece v c H D S ∧
      IsOpen (scaled c H '' rectangle D S) := by
  have hn := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  obtain ⟨f,hx,hf⟩ := QuarticChartFamily.open_chart_of_det (scaled_jacobian c hc H hH x hn)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (inv_ne_zero hn)))
  let e := Homeomorph.sumPiEquivProdPi (Fin 8) (Fin 2) (fun _ => LocalField v)
  have nh : e.symm ⁻¹' (U ∩ f.source) ∈ 𝓝 (e x) := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    rw [e.symm_apply_apply]
    exact inter_mem hU (f.open_source.mem_nhds hx)
  obtain ⟨D₀,hD₀,S₀,hS₀,hs⟩ := mem_nhds_prod_iff.mp nh
  have hop := QuarticLocalChartPiece.norm_level_open
    (mat_continuous (F:=LocalField v)).matrix_det one_ne_zero
  obtain ⟨D,hsD,hxD,hoD,hcD⟩ := localFieldVector_compact_open_nhds v
    (inter_mem hD₀ (hop.mem_nhds (show (e x).1 ∈ _ from hd)))
  obtain ⟨S,hsS,hxS,hoS,hcS⟩ := localFieldVector_compact_open_nhds v hS₀
  have hsub : rectangle D S ⊆ U ∩ f.source := by
    intro z hz
    have hz' : e.symm (e z) ∈ U ∩ f.source := hs (show e z ∈ D₀ ×ˢ S₀ from
      ⟨(hsD hz.1).1,hsS hz.2⟩)
    rwa [e.symm_apply_apply] at hz'
  have ho : IsOpen (rectangle D S) := (hoD.prod hoS).preimage e.continuous
  refine ⟨D,S,⟨hxD,hxS⟩,hsub.trans inter_subset_left,⟨hc,hH,hoD,hcD,hoS,hcS,
    fun _ ht => (hsD ht).2,?_⟩,?_⟩
  · rw [←hf]
    exact f.injOn.mono (hsub.trans inter_subset_right)
  · rw [←hf]
    exact f.isOpen_image_of_subset_source ho (hsub.trans inter_subset_right)

theorem Piece.shrink (h : Piece v c H D S)
    {D' : Set (Fin 8 → LocalField v)} {S' : Set (Fin 2 → LocalField v)}
    (hD : D' ⊆ D) (oD : IsOpen D') (cD : IsCompact D')
    (hS : S' ⊆ S) (oS : IsOpen S') (cS : IsCompact S') :
    Piece v c H D' S' :=
  ⟨h.scale,h.det,oD,cD,oS,cS,fun _ ht => h.unit _ (hD ht),
    h.inj.mono (show rectangle D' S' ⊆ rectangle D S from fun _ hx => ⟨hD hx.1,hS hx.2⟩)⟩

end Projection
end SelmerRank.CubicLocalChange
