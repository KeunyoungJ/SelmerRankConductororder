import SelmerRank.CubicWeilLattice

/-! Transport the three ideal lattices by an ordinary archimedean matrix.
The scalar accounts for both the finite ideal norm and the mixed
embedding covolume. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open ZSpan MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module Set
open SelmerRank.QuarticArchChart SelmerRank.QuarticPoint
open scoped Classical NumberField ENNReal MatrixGroups Topology

namespace SelmerRank.CubicWeilLattice
variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

abbrev RegularMatrix (K : Type) [Field K] := {A : Matrices K // ∀ v, (A v).det ≠ 0}

def mixedMatrix (A : Matrices K) : Matrix (Fin 3) (Fin 3) (mixedSpace K) :=
  fun i j => InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => A v i j)

def operator (A : Matrices K) : Space K →ₗ[ℝ] Space K where
  toFun := (mixedMatrix A).mulVec
  map_add' := fun _ _ => Matrix.mulVec_add _ _ _
  map_smul' r x := by
    funext i
    change (∑ j, mixedMatrix A i j * (r • x j)) = r • ∑ j, mixedMatrix A i j * x j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _

theorem operator_apply (A : Matrices K) (x : Space K) :
    tupleEquiv K (operator A x) = act A (tupleEquiv K x) := by
  funext v i
  change mixedTuple (∑ j, mixedMatrix A i j * x j) v = ∑ j, A v i j * mixedTuple (x j) v
  let e := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
  rw [← tupleEquiv_mul, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,Pi.mul_apply,tupleEquiv_mul]
  change (e (e.symm (fun v => A v i j))) v * _ = _
  rw [e.apply_symm_apply]
  exact congrArg (A v i j * ·) (tupleEquiv_mul _ _)

theorem operator_injective (A : RegularMatrix K) : Function.Injective (operator A.val) := by
  intro x y h
  apply (tupleEquiv K).injective
  have he := congrArg (tupleEquiv K) h
  rw [operator_apply,operator_apply] at he
  funext v
  exact (Matrix.mulVec_injective_of_det_ne_zero (A.property v)) (congrFun he v)

def matrixEquiv (A : RegularMatrix K) : Space K ≃L[ℝ] Space K :=
  (LinearEquiv.ofBijective (operator A.val)
    ⟨operator_injective A, (LinearMap.injective_iff_surjective).mp (operator_injective A)⟩).toContinuousLinearEquiv

theorem matrixEquiv_map (A : RegularMatrix K) :
    Measure.map (matrixEquiv A) volume = ENNReal.ofReal (modulus A.val)⁻¹ • volume := by
  have hm : Measurable (tupleEquiv K) := mixedVector_measurable 3
  have ha : Measurable (act A.val) :=
    Measurable.of_eval fun v => (show Measurable (A.val v).mulVec from by
      change Measurable (fun (x : Fin 3 → v.Completion) i => ∑ j, A.val v i j * x j)
      fun_prop).comp (measurable_pi_apply v)
  let : BorelSpace (mixedSpace K) := inferInstance
  let : BorelSpace (Space K) := Pi.borelSpace
  let : StandardBorelSpace (Space K) := inferInstance
  apply (hm.measurableEmbedding (tupleEquiv K).injective).map_injective
  rw [Measure.map_map hm (matrixEquiv A).continuous.measurable,
    show (tupleEquiv K) ∘ matrixEquiv A = act A.val ∘ tupleEquiv K from
      funext (operator_apply A.val), ← Measure.map_map ha hm, Measure.map_smul _ hm.aemeasurable,
    tupleEquiv_map, act_map _ A.property]

def moved (I : Ideals K) (A : RegularMatrix K) :
    Submodule ℤ (CubicWeilValue.Index K → ℝ) :=
  ZLattice.comap ℝ (lattice I) ((matrixEquiv A).trans (coords K)).symm.toLinearMap

instance moved_discrete (I : Ideals K) (A : RegularMatrix K) :
    DiscreteTopology (moved I A) := by unfold moved; infer_instance

instance moved_zlattice (I : Ideals K) (A : RegularMatrix K) :
    IsZLattice ℝ (moved I A) := by unfold moved; infer_instance

theorem moved_covolume (I : Ideals K) (A : RegularMatrix K) :
    ZLattice.covolume (moved I A) = modulus A.val * ZLattice.covolume (lattice I) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Space K) := Pi.borelSpace
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Space K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure (mixedSpace K)))
  let e := (matrixEquiv A).trans (coords K)
  have hp := modulus_pos A.val A.property
  let ν := ENNReal.ofReal (modulus A.val)⁻¹ • (volume : Measure (CubicWeilValue.Index K → ℝ))
  let : Measure.IsAddHaarMeasure ν :=
    Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hp)).ne'
      ENNReal.ofReal_ne_top
  have he : MeasurePreserving e volume ν := by
    refine ⟨e.continuous.measurable,?_⟩
    change Measure.map (coords K ∘ matrixEquiv A) volume = _
    rw [← Measure.map_map (coords K).continuous.measurable (matrixEquiv A).continuous.measurable,
      matrixEquiv_map, Measure.map_smul _ (coords K).continuous.measurable.aemeasurable,
      coords_measurePreserving.map_eq]
  have h := ZLattice.covolume_comap (lattice I) volume ν (e:=e.symm)
    (MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv he)
  rw [show ZLattice.comap ℝ (lattice I) e.symm.toLinearMap = moved I A from rfl] at h
  rw [← h, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ (moved I A)) _),
    ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ (moved I A)) _)]
  simp only [ν,Measure.real_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)]
  field_simp

def volumeFactor (I : Ideals K) (A : RegularMatrix K) :=
  modulus A.val * ZLattice.covolume (lattice I)

theorem factor_pos (I : Ideals K) (A : RegularMatrix K) : 0 < volumeFactor I A := by
  rw [volumeFactor, ← moved_covolume]
  exact ZLattice.covolume_pos _ _

def scale (I : Ideals K) (A : RegularMatrix K) : ℝ :=
  (volumeFactor I A)⁻¹ ^ (1 / (3 * (finrank ℚ K : ℝ)))

theorem scale_pos (I : Ideals K) (A : RegularMatrix K) : 0 < scale I A :=
  Real.rpow_pos_of_pos (inv_pos.mpr (factor_pos I A)) _

theorem scale_pow (I : Ideals K) (A : RegularMatrix K) :
    scale I A ^ (3 * finrank ℚ K) = (volumeFactor I A)⁻¹ := by
  have h : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  rw [scale, ← Real.rpow_mul_natCast (inv_nonneg.mpr (factor_pos I A).le), Nat.cast_mul,
    Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]

def normalized (I : Ideals K) (A : RegularMatrix K) : RegularMatrix K :=
  ⟨fun v => quarticArchReal v (scale I A) • A.val v,fun v => by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ (quarticArchReal_isometry v).injective).mpr
      (scale_pos I A).ne')) (A.property v)⟩

theorem normalized_modulus (I : Ideals K) (A : RegularMatrix K) :
    modulus (normalized I A).val = (volumeFactor I A)⁻¹ * modulus A.val := by
  unfold modulus
  simp only [normalized,Matrix.det_smul,Fintype.card_fin,norm_mul,norm_pow,quarticArchReal_norm,
    abs_of_pos (scale_pos I A),mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ← pow_mul, scale_pow]

theorem normalized_covolume (I : Ideals K) (A : RegularMatrix K) :
    ZLattice.covolume (moved I (normalized I A)) = 1 := by
  rw [moved_covolume, normalized_modulus, mul_assoc]
  exact inv_mul_cancel₀ (factor_pos I A).ne'

def vector (I : Ideals K) (A : RegularMatrix K) (z : Fin 3 → K) :
    CubicWeilValue.Index K → ℝ :=
  coords K (matrixEquiv (normalized I A) (fun i => mixedEmbedding K (z i)))

theorem vector_bijOn (I : Ideals K) (A : RegularMatrix K) :
    BijOn (fun z : CubicWeilValue.RationalVectors K => vector I A z.val)
      {z | ∀ i, z.val i ∈ (I i).val} ((moved I (normalized I A) : Set _) \ {0}) := by
  let e := (matrixEquiv (normalized I A)).trans (coords K)
  let a := fun z : Fin 3 → K => fun i => mixedEmbedding K (z i)
  have hi : Function.Injective a := fun _ _ h => funext fun i => mixedEmbedding_injective K (congrFun h i)
  have h0 : a 0 = 0 := by funext i; exact map_zero _
  refine ⟨?_,?_,?_⟩
  · intro z hz
    change e (a z.val) ∈ _ \ {0}
    constructor
    · change e.symm (e (a z.val)) ∈ lattice I
      rw [e.symm_apply_apply,lattice_mem]
      exact ⟨z.val,hz,rfl⟩
    · intro he
      exact z.property (hi (e.injective (he.trans ((congrArg e h0).trans e.map_zero).symm)))
  · intro x _ y _ h
    exact Subtype.ext (hi (e.injective h))
  · rintro y ⟨hy,hy'⟩
    change e.symm y ∈ lattice I at hy
    obtain ⟨z,hz,h⟩ := (lattice_mem _ _).mp hy
    have h' : e (a z) = y := (congrArg e h).trans (e.apply_symm_apply y)
    have hn : z ≠ 0 := by
      intro he
      rw [he,h0,map_zero] at h'
      exact hy' h'.symm
    exact ⟨⟨z,hn⟩,hz,h'⟩

local instance (v : InfinitePlace K) : MeasurableSpace (Matrix (Fin 3) (Fin 3) v.Completion) :=
  inferInstanceAs (MeasurableSpace (Fin 3 → Fin 3 → v.Completion))
local instance (v : InfinitePlace K) : BorelSpace (Matrix (Fin 3) (Fin 3) v.Completion) :=
  inferInstanceAs (BorelSpace (Fin 3 → Fin 3 → v.Completion))

theorem vector_measurable (I : Ideals K) (z : Fin 3 → K) :
    Measurable (fun A : RegularMatrix K => vector I A z) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Space K) := Pi.borelSpace
  have hm : Measurable (fun A : RegularMatrix K => scale I A) := by
    have hdet (v : InfinitePlace K) : Measurable (fun A : RegularMatrix K => (A.val v).det) := by
      have hd : Continuous (fun M : Matrix (Fin 3) (Fin 3) v.Completion => M.det) := continuous_id.matrix_det
      exact hd.measurable.comp ((measurable_pi_apply v).comp measurable_subtype_coe)
    unfold scale volumeFactor modulus
    exact (Real.continuous_rpow_const (by positivity)).measurable.comp
      ((Finset.measurable_prod _ fun v _ => (hdet v).norm.pow_const _).mul measurable_const).inv
  have hp (v : InfinitePlace K) : Measurable (fun A : RegularMatrix K =>
      quarticArchReal v (scale I A)) :=
    (quarticArchReal_isometry v).continuous.measurable.comp hm
  have hf (i j : Fin 3) : Measurable (fun A : RegularMatrix K => mixedMatrix (normalized I A).val i j) := by
    simp only [mixedMatrix,InfiniteAdeleRing.ringEquiv_mixedSpace_apply,normalized,Matrix.smul_apply,
      smul_eq_mul]
    apply Measurable.prodMk
    · exact Measurable.of_eval fun v => (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.measurable.comp
        ((hp v.val).mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          ((measurable_pi_apply v.val).comp measurable_subtype_coe))))
    · exact Measurable.of_eval fun v => (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.measurable.comp
        ((hp v.val).mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          ((measurable_pi_apply v.val).comp measurable_subtype_coe))))
  apply (coords K).continuous.measurable.comp
  apply Measurable.of_eval
  intro i
  change Measurable (fun A : RegularMatrix K =>
    ∑ j, mixedMatrix (normalized I A).val i j * mixedEmbedding K (z j))
  exact Finset.measurable_sum _ fun j _ => (hf i j).mul measurable_const

section Pushforward

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
    (I : X → Ideals K) (A : X → RegularMatrix K)

def admitted : Set (X × CubicWeilValue.RationalVectors K) :=
  {p | ∀ i, p.2.val i ∈ (I p.1 i).val}

theorem vector_pushforward
    [MeasurableSpace (CubicWeilValue.RationalVectors K)]
    [Countable (CubicWeilValue.RationalVectors K)]
    (ha : MeasurableSet (admitted I))
    (hp : Measurable (fun p : X × CubicWeilValue.RationalVectors K =>
      vector (I p.1) (A p.1) p.2.val))
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (he : Measure.map (fun p : X × CubicWeilValue.RationalVectors K =>
      vector (I p.1) (A p.1) p.2.val) ((μ.prod Measure.count).restrict (admitted I)) = C • volume) :
    μ univ = C := by
  have hb : ∀ᵐ x ∂μ, BijOn (fun z : CubicWeilValue.RationalVectors K => vector (I x) (A x) z.val)
      {z | ∀ i, z.val i ∈ (I x i).val} ((moved (I x) (normalized (I x) (A x)) : Set _) \ {0}) :=
    Filter.Eventually.of_forall fun x => vector_bijOn (I x) (A x)
  exact CubicWeilValue.volume_of_pushforward μ
    (fun x => moved (I x) (normalized (I x) (A x)))
    (Filter.Eventually.of_forall fun x => normalized_covolume _ _)
    ha hp hb C hC he

end Pushforward

end SelmerRank.CubicWeilLattice
