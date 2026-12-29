import SelmerRank.CubicArchTransport
import SelmerRank.CubicShellApplication
import SelmerRank.QuarticArchShellVolume

/-!
The unweighted volume of the cubic section in ar193. A single radius works
on all normalized invariant pairs in the prescribed bounded box. The cut in
the mixed invariant pair is imposed only after multiplying the local maps.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.QuarticPGLChart SelmerRank.QuarticPoint
open scoped Classical ENNReal MatrixGroups Topology NumberField BigOperators

namespace SelmerRank.CubicArchVolume
open CubicPoint QuarticArchChart

section Transport
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    (e : F ≃+* E) (he : Isometry e)

include he in
theorem coords_det (d : ℝ) (hd : ∀ M : Mat F, cubicWindowBox d M → M.det ≠ 0) :
    ∀ M : Mat E, cubicWindowBox d M → M.det ≠ 0 := by
  intro M hM
  let N := M.map e.symm.toRingHom
  have hn : N.map e.toRingHom = M := by ext i j; exact e.apply_symm_apply _
  rw [←hn] at hM ⊢
  exact (e.toRingHom.map_det N).symm.trans_ne
    ((map_ne_zero_iff _ e.injective).mpr (hd N ((coords_windowBox e he d N).mp hM)))

include he in
theorem coords_injective (c : F) (hc : c ≠ 0) (H : Mat F) (d : ℝ)
    (S : Set (Fin 2 → F)) (hi : InjOn (scaled c H) (rectangle (parameters d) S)) :
    InjOn (scaled (e c) (H.map e.toRingHom)) (rectangle (parameters d) (coords e 2 '' S)) := by
  have hr (x : Axis → F) : (e ∘ x) ∈ rectangle (parameters d) (coords e 2 '' S) ↔
      x ∈ rectangle (parameters d) S := by
    change coords e 8 (x ∘ Sum.inl) ∈ parameters d ∧
      coords e 2 (x ∘ Sum.inr) ∈ coords e 2 '' S ↔ _
    rw [←Set.mem_preimage,coords_parameters e he,←Set.mem_preimage (f:=coords e 2),
      Set.preimage_image_eq _ (coords_bijective e 2).1]
    rfl
  intro x hx y hy hxy
  let u := e.symm ∘ x
  let w := e.symm ∘ y
  have hu : e ∘ u = x := funext fun i => e.apply_symm_apply _
  have hw : e ∘ w = y := funext fun i => e.apply_symm_apply _
  rw [←hu] at hx hxy ⊢
  rw [←hw] at hy hxy ⊢
  have h : coeffs (scaled c H u) = coeffs (scaled c H w) := by
    apply (coords_bijective e 10).1
    rw [coords_scaled e c hc,coords_scaled e c hc,hxy]
  have heq : u = w := by
    apply hi ((hr u).mp hx) ((hr w).mp hy)
    funext i
    simpa [coeffs] using congrFun h (cubicAugmentIndex i)
  rw [heq]

end Transport

attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel
attribute [local instance] completionProper completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K]

theorem place_projection (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (v : InfinitePlace K) (μ : Measure v.Completion) [μ.IsAddHaarMeasure]
    (d : ℝ) (hd : ∀ M : Mat v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (c : v.Completion) (hc : c ≠ 0) (H : Mat v.Completion) (hH : H.det ≠ 0)
    {S : Set (Fin 2 → v.Completion)} (hs : MeasurableSet S)
    (hi : InjOn (scaled c H) (rectangle (parameters d) S)) :
    MeasurableSet (region c H (parameters d) S) ∧
      Measure.map pair ((vector μ 10).restrict (region c H (parameters d) S)) =
        factor μ v.mult (parameters d) • (vector μ 2).restrict S := by
  rcases v.isReal_or_isComplex with hr | hz
  · let e := Completion.ringEquivRealOfIsReal hr
    have he : Isometry e := (Completion.isometryEquivRealOfIsReal hr).isometry_toFun
    let : (μ.map e).IsAddHaarMeasure := coords_haar e he μ
    have hm : (H.map e.toRingHom).det ≠ 0 :=
      (e.toRingHom.map_det H).symm.trans_ne ((map_ne_zero_iff _ e.injective).mpr hH)
    have hS := ((coords_continuous e he 2).measurableEmbedding (coords_bijective e 2).1).measurableSet_image' hs
    have h := coords_projection e he μ c hc H d 1 _ hS
      (real_projection v₀ hInv _ d (coords_det e he d hd) _ ((map_ne_zero_iff _ e.injective).mpr hc)
        _ hm hS (coords_injective e he c hc H d S hi))
    rw [Set.preimage_image_eq _ (coords_bijective e 2).1] at h
    rw [hr.mult_eq_one]
    exact h
  · let e := Completion.ringEquivComplexOfIsComplex hz
    have he : Isometry e := (Completion.isometryEquivComplexOfIsComplex hz).isometry_toFun
    let : (μ.map e).IsAddHaarMeasure := coords_haar e he μ
    have hm : (H.map e.toRingHom).det ≠ 0 :=
      (e.toRingHom.map_det H).symm.trans_ne ((map_ne_zero_iff _ e.injective).mpr hH)
    have hS := ((coords_continuous e he 2).measurableEmbedding (coords_bijective e 2).1).measurableSet_image' hs
    have h := coords_projection e he μ c hc H d 2 _ hS
      (complex_projection v₀ hInv _ d (coords_det e he d hd) _ ((map_ne_zero_iff _ e.injective).mpr hc)
        _ hm hS (coords_injective e he c hc H d S hi))
    rw [Set.preimage_image_eq _ (coords_bijective e 2).1] at h
    rw [hz.mult_eq_two]
    exact h

def placeBox (v : InfinitePlace K) (B s : ℝ) : Set (Fin 2 → v.Completion) :=
  {p | ‖p 0‖ ≤ B*s^4 ∧ ‖p 1‖ ≤ B*s^6}

omit [NumberField K] in
theorem placeBox_measurable (v : InfinitePlace K) (B s : ℝ) :
    MeasurableSet (placeBox v B s) :=
  (measurableSet_le (measurable_pi_apply 0).norm measurable_const).inter
    (measurableSet_le (measurable_pi_apply 1).norm measurable_const)

structure GoodWindow (K : Type) [Field K] (B d : ℝ) : Prop where
  det : ∀ v : InfinitePlace K, ∀ M : Mat v.Completion, cubicWindowBox d M → M.det ≠ 0
  inj : ∀ v : InfinitePlace K, ∀ s : ℝ, 0 < s → ∀ H : Mat v.Completion, H.det ≠ 0 →
    InjOn (scaled (quarticArchReal v s) H) (rectangle (parameters d) (placeBox v B s))

theorem uniform_box (B : ℝ) (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, d ≤ r → GoodWindow K B d := by
  have h (v : InfinitePlace K) := uniform_window (Metric.closedBall (0 : Fin 2 → v.Completion) B)
    (isCompact_closedBall _ _)
  choose r hr hu using h
  obtain ⟨v₀,hv₀⟩ := Finite.exists_min r
  refine ⟨r v₀,hr v₀,fun d hd => ⟨fun v => (hu v d (hd.trans (hv₀ v))).1,?_⟩⟩
  intro v s hs H hH
  have hc : quarticArchReal v s ≠ 0 := (map_ne_zero _).mpr hs.ne'
  have hn : ‖quarticArchReal v s‖ = s := (quarticArchReal_norm v s).trans (abs_of_pos hs)
  apply (hu v d (hd.trans (hv₀ v))).2 _ hc H hH
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hB.le]
  intro i
  fin_cases i
  · change ‖((quarticArchReal v s)^4)⁻¹ * p 0‖ ≤ B
    rw [←div_eq_inv_mul,norm_div,norm_pow,hn,div_le_iff₀ (pow_pos hs 4)]
    exact hp.1
  · change ‖((quarticArchReal v s)^6)⁻¹ * p 1‖ ≤ B
    rw [←div_eq_inv_mul,norm_div,norm_pow,hn,div_le_iff₀ (pow_pos hs 6)]
    exact hp.2

def tupleBox (K : Type) [Field K] (B s : ℝ) : Set (ArchVector K 2) :=
  Set.pi Set.univ (fun v => placeBox v B s)

def ShellBound (a : IntegralContent K) (B : ℝ) : Prop :=
  ∀ Z : ℝ, 0 < Z → ∀ p, quarticShellSlice a Z p → mixedPair p ∈ tupleBox K B (cubicShellScale K Z)

theorem shell_uniform (a : IntegralContent K) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ShellBound a B ∧ ∀ d : ℝ, d ≤ r → GoodWindow K B d := by
  obtain ⟨B,hB,h⟩ := quarticShellSlice_scale a
  obtain ⟨r,hr,hu⟩ := uniform_box (K:=K) B hB
  refine ⟨B,r,hB,hr,?_,hu⟩
  intro Z hZ p hp v _
  have he : archQuarticScale K Z = (cubicShellScale K Z)^2 := by
    unfold archQuarticScale cubicShellScale
    rw [←Real.rpow_mul_natCast hZ.le]
    congr 1
    push_cast
    ring
  obtain ⟨ha,hb⟩ := h Z hZ p hp v
  rw [he,←pow_mul] at ha hb
  exact ⟨ha,hb⟩

def archFactor (K : Type) [Field K] [NumberField K] (d : ℝ) : ℝ≥0∞ :=
  ∏ v : InfinitePlace K, factor (mixedPlaceVolume v) v.mult (parameters d)

theorem archFactor_spec {B d : ℝ} (h : GoodWindow K B d) (hd : 0 < d) :
    archFactor K d ≠ 0 ∧ archFactor K d ≠ ⊤ := by
  have hf (v : InfinitePlace K) := parameters_factor (mixedPlaceVolume v) d hd (h.det v) v.mult
  exact ⟨Finset.prod_ne_zero_iff.mpr (fun v _ => (hf v).1),ENNReal.prod_ne_top (fun v _ => (hf v).2)⟩

def translate (g : CubicArchGroup K) (v : InfinitePlace K) : Mat v.Completion :=
  (ProjGenLinGroup.mk_surjective (g v).unop).choose.val

omit [NumberField K] in
theorem translate_det (g : CubicArchGroup K) (v : InfinitePlace K) :
    (translate g v).det ≠ 0 := (ProjGenLinGroup.mk_surjective (g v).unop).choose.det_ne_zero

def tuplePair (x : ArchVector K 10) : ArchVector K 2 := fun v => pair (x v)

omit [NumberField K] in
theorem tuplePair_measurable : Measurable (tuplePair (K:=K)) :=
  Measurable.of_eval (fun v => pair_continuous.measurable.comp (measurable_pi_apply v))

def tupleWindow (B d s : ℝ) (g : CubicArchGroup K) : Set (ArchVector K 10) :=
  Set.pi Set.univ (fun v => region (quarticArchReal v s) (translate g v) (parameters d) (placeBox v B s))

theorem tuple_projection (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    {B d : ℝ} (h : GoodWindow K B d) (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (g : CubicArchGroup K) :
    MeasurableSet (tupleWindow B d s g) ∧
      Measure.map tuplePair ((archVectorHaar mixedPlaceVolume 10).restrict (tupleWindow B d s g)) =
        archFactor K d • (archVectorHaar mixedPlaceVolume 2).restrict (tupleBox K B s) := by
  have hp (v : InfinitePlace K) := place_projection v₀ hInv v (mixedPlaceVolume v) d (h.det v)
    (quarticArchReal v s) ((map_ne_zero _).mpr hs.ne') _ (translate_det g v)
    (placeBox_measurable v B s) (h.inj v s hs _ (translate_det g v))
  refine ⟨MeasurableSet.univ_pi (fun v => (hp v).1),?_⟩
  rw [archVectorHaar,archVectorHaar,tupleWindow,tupleBox,Measure.restrict_pi_pi,Measure.restrict_pi_pi]
  exact pi_map_scaled _ _ (fun _ => pair) (fun _ => pair_continuous.measurable)
    (fun v => factor (mixedPlaceVolume v) v.mult (parameters d))
    (fun v => (parameters_factor (mixedPlaceVolume v) d hd (h.det v) v.mult).2) (fun v => (hp v).2)

open CubicSiegel

theorem pair_window (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    {F : Type} [NontriviallyNormedField F] [CharZero F] (d : ℝ)
    (hd : ∀ M : Mat F, cubicWindowBox d M → M.det ≠ 0)
    (c : F) (hc : c ≠ 0) (H : Mat F) (hH : H.det ≠ 0) (p : Fin 2 → F)
    (w : (PGL(Fin 3,F))ᵐᵒᵖ) (hw : w ∈ cubicWindowPlace F d) :
    pair ((act w (shellRepresentative c p)).transform H).coordinates = p := by
  obtain ⟨t,ht,G,hG,rfl⟩ := window_coordinates hw
  let x : Axis → F := Sum.elim t p
  have he := pair_scaled v₀ hInv c hc H hH x (hd _ ht.choose_spec.1)
  rw [scaled_coordinates c hc] at he
  rw [act_mk,hG]
  exact he

theorem shellSection_eq (p : ArchPair K) (s : ℝ) (hs : 0 < s) (v : InfinitePlace K) :
    cubicShellSection p s v = shellRepresentative (quarticArchReal v s) (mixedPair p v) := by
  rw [shellRepresentative_eq _ ((map_ne_zero _).mpr hs.ne')]
  rfl

theorem shellSection_injective {B d : ℝ} (h : GoodWindow K B d)
    (a : IntegralContent K) (ha : ShellBound a B) (Z : ℝ) (hZ : 0 < Z)
    (p : ArchPair K) (hp : quarticShellSlice a Z p) :
    InjOn (fun w : CubicArchGroup K => w • cubicShellSection p (cubicShellScale K Z))
      (cubicSmallWindow K d) := by
  intro w hw u hu he
  funext v
  let s := cubicShellScale K Z
  have hs : 0 < s := cubicShellScale_pos Z hZ
  have hc : quarticArchReal v s ≠ 0 := (map_ne_zero _).mpr hs.ne'
  have hdet : (1 : Mat v.Completion).det ≠ 0 := by simp
  apply window_injective d _ hc 1 (placeBox v B s) (h.inj v s hs _ hdet)
    (ha Z hZ p hp v trivial) (hw v trivial) (hu v trivial)
  rw [←shellSection_eq p s hs v]
  exact congrFun he v

variable {P D : Type} {Ω : (P × ArchPair K) × D → Prop}

theorem shellWindow_eq (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    {B d : ℝ} (h : GoodWindow K B d) (a : IntegralContent K) (ha : ShellBound a B)
    (Z : ℝ) (hZ : 0 < Z) (g : CubicArchGroup K) (t : P) :
    cubicShellWindow Ω d a Z g t = mixedVector 10 ⁻¹'
      (tuplePair ⁻¹' (mixedPair '' shellBase Ω a Z t) ∩ tupleWindow B d (cubicShellScale K Z) g) := by
  ext y
  let s := cubicShellScale K Z
  have hs : 0 < s := cubicShellScale_pos Z hZ
  have hc (v : InfinitePlace K) : quarticArchReal v s ≠ 0 := (map_ne_zero _).mpr hs.ne'
  let x := mixedVector 10 y
  have hx (v : InfinitePlace K) : (cubicMixedArch y v).coordinates = x v :=
    TernaryCubic.coordinates_ofCoordinates _
  constructor
  · rintro ⟨p,hp,hΩ,w,hw,he⟩
    have heq (v : InfinitePlace K) :
        ((act (w v) (shellRepresentative (quarticArchReal v s) (mixedPair p v))).transform
          (translate g v)).coordinates = x v := by
      rw [←shellSection_eq p s hs v,←hx v,he]
      rfl
    refine ⟨⟨p,⟨hp,hΩ⟩,?_⟩,?_⟩
    · funext v
      change mixedPair p v = pair (x v)
      rw [←heq v,pair_window v₀ hInv d (h.det v) _ (hc v) _ (translate_det g v) _ _ (hw v trivial)]
    · intro v _
      exact (region_window_iff d (h.det v) _ (hc v) (translate g v) (placeBox v B s) (x v)).mpr
        ⟨mixedPair p v,ha Z hZ p hp v trivial,w v,hw v trivial,heq v⟩
  · rintro ⟨⟨p,hp,he⟩,hw⟩
    change mixedPair p = tuplePair x at he
    have hlocal (v : InfinitePlace K) : ∃ w ∈ cubicWindowPlace v.Completion d,
        ((act w (shellRepresentative (quarticArchReal v s) (mixedPair p v))).transform
          (translate g v)).coordinates = x v := by
      obtain ⟨q,_,w,hw',heq⟩ :=
        (region_window_iff d (h.det v) _ (hc v) (translate g v) (placeBox v B s) (x v)).mp (hw v trivial)
      have hq : mixedPair p v = q := by
        rw [he,tuplePair,←heq]
        exact pair_window v₀ hInv d (h.det v) _ (hc v) _ (translate_det g v) _ _ hw'
      exact ⟨w,hw',by rw [hq]; exact heq⟩
    choose w hw' heq using hlocal
    refine ⟨p,hp.1,hp.2,w,fun v _ => hw' v,?_⟩
    funext v
    apply Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates
    rw [hx v,archAct,archAct,shellSection_eq p s hs v]
    exact (heq v).symm

/-- A cut in the invariant pair can depend simultaneously on all places. -/
theorem shellWindow_volume (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    {B d : ℝ} (h : GoodWindow K B d) (hd : 0 < d) (a : IntegralContent K) (ha : ShellBound a B)
    (Z : ℝ) (hZ : 0 < Z) (g : CubicArchGroup K) (t : P) (hm : MeasurableSet (shellBase Ω a Z t)) :
    volume (cubicShellWindow Ω d a Z g t) = archFactor K d * volume (shellBase Ω a Z t) := by
  have hi := mixedPair_embedding.measurableSet_image' hm
  have hp := hi.preimage tuplePair_measurable
  have hs : mixedPair '' shellBase Ω a Z t ⊆ tupleBox K B (cubicShellScale K Z) := by
    rintro _ ⟨p,hp,rfl⟩
    exact ha Z hZ p hp.1
  obtain ⟨hw,hmap⟩ := tuple_projection v₀ hInv h hd _ (cubicShellScale_pos (K:=K) Z hZ) g
  rw [shellWindow_eq v₀ hInv h a ha Z hZ g t,←Measure.map_apply (mixedVector_measurable 10) (hp.inter hw),
    mixedVector_map,←Measure.restrict_apply hp,←Measure.map_apply tuplePair_measurable hi,hmap,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hi,Set.inter_eq_self_of_subset_left hs,
    ←mixedPair_map,Measure.map_apply mixedPair_measurable hi,Set.preimage_image_eq _ mixedPair_embedding.injective]

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

theorem shellWindow_volume_real (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    {B d : ℝ} (h : GoodWindow K B d) (hd : 0 < d) (a : IntegralContent K) (ha : ShellBound a B)
    (Z : ℝ) (hZ : 0 < Z) (g : CubicArchGroup K) (t : P) (hΩ : RealExpRegion _ Ω) :
    volume.real (cubicShellWindow Ω d a Z g t) =
      (archFactor K d).toReal * volume.real (shellBase Ω a Z t) := by
  rw [measureReal_def,measureReal_def,shellWindow_volume v₀ hInv h hd a ha Z hZ g t
    (shellBase_measurable hΩ a Z t),ENNReal.toReal_mul]

/-- The radius only depends on the field and content. The real-valued
formula holds for every translated shell and every definable label cut. -/
theorem shellWindow_uniform (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (a : IntegralContent K) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r →
      (∀ v : InfinitePlace K, ∀ M : Mat v.Completion, cubicWindowBox d M → M.det ≠ 0) ∧
      archFactor K d ≠ 0 ∧ archFactor K d ≠ ⊤ ∧
      ∀ Z : ℝ, 0 < Z →
      (∀ p, quarticShellSlice a Z p →
        InjOn (fun w : CubicArchGroup K => w • cubicShellSection p (cubicShellScale K Z))
          (cubicSmallWindow K d)) ∧
      ∀ Ω : (P × ArchPair K) × D → Prop, RealExpRegion _ Ω → ∀ g : CubicArchGroup K, ∀ t : P,
        volume.real (cubicShellWindow Ω d a Z g t) =
          (archFactor K d).toReal * volume.real (shellBase Ω a Z t) := by
  obtain ⟨B,r,_,hr,ha,h⟩ := shell_uniform a
  refine ⟨r,hr,fun d hd hdr => ?_⟩
  have hw := h d hdr
  obtain ⟨h₀,htop⟩ := archFactor_spec hw hd
  exact ⟨hw.det,h₀,htop,fun Z hZ =>
    ⟨shellSection_injective hw a ha Z hZ,fun _ hΩ g t =>
      shellWindow_volume_real v₀ hInv hw hd a ha Z hZ g t hΩ⟩⟩

end SelmerRank.CubicArchVolume
