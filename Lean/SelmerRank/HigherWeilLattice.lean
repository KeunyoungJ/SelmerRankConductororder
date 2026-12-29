import SelmerRank.CubicWeilNormalize
import SelmerRank.CubicArchResidueDiscrepancy
import SelmerRank.QuarticArchMixedHaar
import SelmerRank.QuarticArchChartJacobian
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing

/-! Normalized ideal lattices and first-column transport in arbitrary positive rank. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module Module.Free Set
open SelmerRank.QuarticArchChart SelmerRank.QuarticPoint
open scoped Classical NumberField ENNReal MatrixGroups Topology

namespace SelmerRank.HigherWeilLattice
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

abbrev Index (m : ℕ) (K : Type) [Field K] [NumberField K] := Fin (m*finrank ℚ K)
abbrev RationalVectors (m : ℕ) (K : Type) [Field K] := {z : Fin m → K // z ≠ 0}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] completionProper completionCharZero mixedPlaceVolume_haar

abbrev Ideals (m : ℕ) (K : Type) [Field K] [NumberField K] := Fin m → (NFFractionalIdeal K)ˣ
abbrev Space (m : ℕ) (K : Type) [Field K] [NumberField K] := Fin m → mixedSpace K

def lattice (I : Ideals m K) : Submodule ℤ (Space m K) :=
  Submodule.pi univ (fun i => idealLattice K (I i))

def basis (I : Ideals m K) : Basis (Σ i : Fin m, ChooseBasisIndex ℤ (I i)) ℝ (Space m K) :=
  Pi.basis (fun i => fractionalIdealLatticeBasis K (I i))

theorem basis_span (I : Ideals m K) :
    Submodule.span ℤ (range (basis I)) = lattice I := by
  ext x
  rw [lattice,Submodule.mem_pi,Basis.mem_span_iff_repr_mem]
  simp only [Set.mem_univ, true_implies]
  simp_rw [← span_idealLatticeBasis,Basis.mem_span_iff_repr_mem]
  simp only [basis,Sigma.forall,Pi.basis_repr]

instance lattice_discrete (I : Ideals m K) : DiscreteTopology (lattice I) := by
  rw [←basis_span]
  infer_instance

instance lattice_isZLattice (I : Ideals m K) : IsZLattice ℝ (lattice I) := by
  constructor
  rw [←basis_span]
  exact ZSpan.span_top _

theorem lattice_mem (I : Ideals m K) (x : Space m K) :
    x ∈ lattice I ↔ ∃ a : Fin m → K, (∀ i, a i ∈ (I i).val) ∧
      (fun i => mixedEmbedding K (a i)) = x := by
  rw [lattice,Submodule.mem_pi]
  simp only [Set.mem_univ,true_implies,mem_idealLattice]
  constructor
  · intro h
    choose a ha he using h
    exact ⟨a,ha,funext he⟩
  · rintro ⟨a,ha,rfl⟩ i
    exact ⟨a i,ha i,rfl⟩

theorem lattice_covolume (I : Ideals m K) :
    ZLattice.covolume (lattice I) =
      (∏ i, (FractionalIdeal.absNorm (I i).val:ℝ)) *
        ZLattice.covolume (mixedEmbedding.integerLattice K)^m := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : BorelSpace (Space m K) := Pi.borelSpace
  let : Measure.IsAddHaarMeasure (volume : Measure (Space m K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin m => (volume : Measure (mixedSpace K)))
  have hfd : IsAddFundamentalDomain (lattice I) (ZSpan.fundamentalDomain (basis I)) volume := by
    rw [← basis_span]
    exact ZSpan.isAddFundamentalDomain _ _
  have he : ZSpan.fundamentalDomain (basis I) =
      Set.pi univ (fun i => ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (I i))) := by
    ext x
    rw [ZSpan.mem_fundamentalDomain,Set.mem_pi]
    simp only [basis,Sigma.forall,Pi.basis_repr,Set.mem_univ,true_implies,ZSpan.mem_fundamentalDomain]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hfd,he,Measure.real_def,volume_pi_pi,
    ENNReal.toReal_prod]
  have hv (i : Fin m) : (volume (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K
      (I i)))).toReal = (FractionalIdeal.absNorm (I i).val:ℝ)*ZLattice.covolume (mixedEmbedding.integerLattice K) := by
    rw [← Measure.real_def,← ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (fundamentalDomain_idealLattice K (I i)),idealLattice_covolume]
  simp_rw [hv]
  rw [Finset.prod_mul_distrib]
  simp

abbrev VecIndex (m : ℕ) (K : Type) [Field K] [NumberField K] := Σ _ : Fin m, index K

def std (m : ℕ) (K : Type) [Field K] [NumberField K] :
    Basis (VecIndex m K) ℝ (Space m K) := Pi.basis (fun _ => stdBasis K)

def coords (m : ℕ) (K : Type) [Field K] [NumberField K] :
    Space m K ≃L[ℝ] (Index m K → ℝ) :=
  ((std m K).reindex (Fintype.equivFinOfCardEq (by
    simp only [VecIndex,Fintype.card_sigma,archCoordinates_index_card,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl))).equivFunL

theorem std_volume : volume (ZSpan.fundamentalDomain (std m K)) = 1 := by
  have he : ZSpan.fundamentalDomain (std m K) =
      Set.pi univ (fun _ : Fin m => ZSpan.fundamentalDomain (stdBasis K)) := by
    ext x
    rw [ZSpan.mem_fundamentalDomain,Set.mem_pi]
    simp only [std,Sigma.forall,Pi.basis_repr,Set.mem_univ,true_implies,ZSpan.mem_fundamentalDomain]
  rw [he,volume_pi_pi]
  simp [volume_fundamentalDomain_stdBasis]

theorem coords_measurePreserving : MeasurePreserving (coords m K) volume volume := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Space m K) := Pi.borelSpace
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Space m K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin m => (volume : Measure (mixedSpace K)))
  refine ⟨(coords m K).continuous.measurable,?_⟩
  have he : (std m K).addHaar = (volume : Measure (Space m K)) := by
    rw [Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
      ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (std m K) volume),std_volume]
  rw [← he,Basis.map_addHaar]
  have hb : (std m K).map (coords m K).toLinearEquiv =
      (Pi.basisFun ℝ (Index m K)).reindex
        (Fintype.equivFinOfCardEq (by
          simp only [VecIndex,Fintype.card_sigma,archCoordinates_index_card,Finset.sum_const,
            Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          rfl)).symm := by
    ext i j
    simp [coords,Basis.equivFunL,Pi.single_apply,Finsupp.single_apply,eq_comm]
  rw [hb,Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
    ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume),
    ZSpan.fundamentalDomain_reindex,ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
  simp [Real.volume_Ico]

def tupleEquiv (m : ℕ) (K : Type) [Field K] [NumberField K] :
    Space m K ≃ ArchVector K m where
  toFun := mixedVector m
  invFun y i := InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => y v i)
  left_inv x := by
    funext i
    ext v
    · simp [mixedVector,mixedTuple,archCompletionOfMixed,v.property]
      exact (Completion.ringEquivRealOfIsReal v.property).apply_symm_apply _
    · simp [mixedVector,mixedTuple,archCompletionOfMixed,not_isReal_iff_isComplex.mpr v.property]
      exact (Completion.ringEquivComplexOfIsComplex v.property).apply_symm_apply _
  right_inv y := by
    funext v i
    simp only [mixedVector,mixedTuple,archCompletionOfMixed,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    split
    · rename_i h
      exact (Completion.ringEquivRealOfIsReal h).symm_apply_apply _
    · rename_i h
      exact (Completion.ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp h)).symm_apply_apply _

theorem tupleEquiv_map : Measure.map (tupleEquiv m K) volume =
    archVectorHaar (K:=K) mixedPlaceVolume m := mixedVector_map m

abbrev Matrices (m : ℕ) (K : Type) [Field K] := ∀ v : InfinitePlace K, Matrix (Fin m) (Fin m) v.Completion

def act (A : Matrices m K) (x : ArchVector K m) : ArchVector K m :=
  fun v => (A v).mulVec (x v)

def modulus (A : Matrices m K) : ℝ := ∏ v, ‖(A v).det‖ ^ v.mult

theorem modulus_pos (A : Matrices m K) (h : ∀ v, (A v).det ≠ 0) : 0 < modulus A :=
  Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.mpr (h v)) _

theorem act_map (A : Matrices m K) (h : ∀ v, (A v).det ≠ 0) :
    Measure.map (act A) (archVectorHaar mixedPlaceVolume m) =
      ENNReal.ofReal (modulus A)⁻¹ • archVectorHaar mixedPlaceVolume m := by
  let μ := fun v : InfinitePlace K => CubicWeilLattice.vectorMeasure (m:=m) (mixedPlaceVolume v)
  have hm (v : InfinitePlace K) : Measurable (A v).mulVec := by
    change Measurable (fun (x : Fin m → v.Completion) i => ∑ j, A v i j * x j)
    fun_prop
  have he := pi_map_scaled μ μ (fun v => (A v).mulVec) hm
    (fun v => ENNReal.ofReal (‖(A v).det‖⁻¹ ^ v.mult))
    (fun _ => ENNReal.ofReal_ne_top) (fun v => CubicWeilLattice.place_matrix v _ (h v))
  simp_rw [inv_pow] at he
  rw [modulus, ← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg]
  · exact he
  · exact fun _ _ => by positivity

abbrev RegularMatrix (m : ℕ) (K : Type) [Field K] := {A : Matrices m K // ∀ v, (A v).det ≠ 0}

def mixedMatrix (A : Matrices m K) : Matrix (Fin m) (Fin m) (mixedSpace K) :=
  fun i j => InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => A v i j)

def operator (A : Matrices m K) : Space m K →ₗ[ℝ] Space m K where
  toFun := (mixedMatrix A).mulVec
  map_add' := fun _ _ => Matrix.mulVec_add _ _ _
  map_smul' r x := by
    funext i
    change (∑ j, mixedMatrix A i j * (r • x j)) = r • ∑ j, mixedMatrix A i j * x j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _

theorem operator_apply (A : Matrices m K) (x : Space m K) :
    tupleEquiv m K (operator A x) = act A (tupleEquiv m K x) := by
  funext v i
  change mixedTuple (∑ j, mixedMatrix A i j * x j) v = ∑ j, A v i j * mixedTuple (x j) v
  let e := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
  rw [← CubicWeilLattice.tupleEquiv_mul, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,Pi.mul_apply,CubicWeilLattice.tupleEquiv_mul]
  change (e (e.symm (fun v => A v i j))) v * _ = _
  rw [e.apply_symm_apply]
  exact congrArg (A v i j * ·) (CubicWeilLattice.tupleEquiv_mul _ _)

theorem operator_injective (A : RegularMatrix m K) : Function.Injective (operator A.val) := by
  intro x y h
  apply (tupleEquiv m K).injective
  have he := congrArg (tupleEquiv m K) h
  rw [operator_apply,operator_apply] at he
  funext v
  exact (Matrix.mulVec_injective_of_det_ne_zero (A.property v)) (congrFun he v)

def matrixEquiv (A : RegularMatrix m K) : Space m K ≃L[ℝ] Space m K :=
  (LinearEquiv.ofBijective (operator A.val)
    ⟨operator_injective A, (LinearMap.injective_iff_surjective).mp (operator_injective A)⟩).toContinuousLinearEquiv

theorem matrixEquiv_map (A : RegularMatrix m K) :
    Measure.map (matrixEquiv A) volume = ENNReal.ofReal (modulus A.val)⁻¹ • volume := by
  have hm : Measurable (tupleEquiv m K) := mixedVector_measurable m
  have ha : Measurable (act A.val) :=
    Measurable.of_eval fun v => (show Measurable (A.val v).mulVec from by
      change Measurable (fun (x : Fin m → v.Completion) i => ∑ j, A.val v i j * x j)
      fun_prop).comp (measurable_pi_apply v)
  let : BorelSpace (mixedSpace K) := inferInstance
  let : BorelSpace (Space m K) := Pi.borelSpace
  let : StandardBorelSpace (Space m K) := inferInstance
  apply (hm.measurableEmbedding (tupleEquiv m K).injective).map_injective
  rw [Measure.map_map hm (matrixEquiv A).continuous.measurable,
    show (tupleEquiv m K) ∘ matrixEquiv A = act A.val ∘ tupleEquiv m K from
      funext (operator_apply A.val), ← Measure.map_map ha hm, Measure.map_smul _ hm.aemeasurable,
    tupleEquiv_map, act_map _ A.property]

def moved (I : Ideals m K) (A : RegularMatrix m K) :
    Submodule ℤ (Index m K → ℝ) :=
  ZLattice.comap ℝ (lattice I) ((matrixEquiv A).trans (coords m K)).symm.toLinearMap

instance moved_discrete (I : Ideals m K) (A : RegularMatrix m K) :
    DiscreteTopology (moved I A) := by unfold moved; infer_instance

instance moved_zlattice (I : Ideals m K) (A : RegularMatrix m K) :
    IsZLattice ℝ (moved I A) := by unfold moved; infer_instance

theorem moved_covolume (I : Ideals m K) (A : RegularMatrix m K) :
    ZLattice.covolume (moved I A) = modulus A.val * ZLattice.covolume (lattice I) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Space m K) := Pi.borelSpace
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Space m K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin m => (volume : Measure (mixedSpace K)))
  let e := (matrixEquiv A).trans (coords m K)
  have hp := modulus_pos A.val A.property
  let ν := ENNReal.ofReal (modulus A.val)⁻¹ • (volume : Measure (Index m K → ℝ))
  let : Measure.IsAddHaarMeasure ν :=
    Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hp)).ne'
      ENNReal.ofReal_ne_top
  have he : MeasurePreserving e volume ν := by
    refine ⟨e.continuous.measurable,?_⟩
    change Measure.map (coords m K ∘ matrixEquiv A) volume = _
    rw [← Measure.map_map (coords m K).continuous.measurable (matrixEquiv A).continuous.measurable,
      matrixEquiv_map, Measure.map_smul _ (coords m K).continuous.measurable.aemeasurable,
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

def volumeFactor (I : Ideals m K) (A : RegularMatrix m K) :=
  modulus A.val * ZLattice.covolume (lattice I)

theorem factor_pos (I : Ideals m K) (A : RegularMatrix m K) : 0 < volumeFactor I A := by
  rw [volumeFactor, ← moved_covolume]
  exact ZLattice.covolume_pos _ _

def scale (I : Ideals m K) (A : RegularMatrix m K) : ℝ :=
  (volumeFactor I A)⁻¹ ^ (1 / ((m:ℝ) * (finrank ℚ K : ℝ)))

theorem scale_pos (I : Ideals m K) (A : RegularMatrix m K) : 0 < scale I A :=
  Real.rpow_pos_of_pos (inv_pos.mpr (factor_pos I A)) _

variable [NeZero m]

theorem scale_pow (I : Ideals m K) (A : RegularMatrix m K) :
    scale I A ^ (m * finrank ℚ K) = (volumeFactor I A)⁻¹ := by
  have h : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [scale, ← Real.rpow_mul_natCast (inv_nonneg.mpr (factor_pos I A).le), Nat.cast_mul,
    one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]

def normalized (I : Ideals m K) (A : RegularMatrix m K) : RegularMatrix m K :=
  ⟨fun v => quarticArchReal v (scale I A) • A.val v,fun v => by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ (quarticArchReal_isometry v).injective).mpr
      (scale_pos I A).ne')) (A.property v)⟩

theorem normalized_modulus (I : Ideals m K) (A : RegularMatrix m K) :
    modulus (normalized I A).val = (volumeFactor I A)⁻¹ * modulus A.val := by
  unfold modulus
  simp only [normalized,Matrix.det_smul,Fintype.card_fin,norm_mul,norm_pow,quarticArchReal_norm,
    abs_of_pos (scale_pos I A),mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ← pow_mul, scale_pow]

theorem normalized_covolume (I : Ideals m K) (A : RegularMatrix m K) :
    ZLattice.covolume (moved I (normalized I A)) = 1 := by
  rw [moved_covolume, normalized_modulus, mul_assoc]
  exact inv_mul_cancel₀ (factor_pos I A).ne'

def vector (I : Ideals m K) (A : RegularMatrix m K) (z : Fin m → K) :
    Index m K → ℝ :=
  coords m K (matrixEquiv (normalized I A) (fun i => mixedEmbedding K (z i)))

omit [NeZero m] in
theorem vector_bijOn (I : Ideals m K) (A : RegularMatrix m K) :
    BijOn (fun z : RationalVectors m K => vector I A z.val)
      {z | ∀ i, z.val i ∈ (I i).val} ((moved I (normalized I A) : Set _) \ {0}) := by
  let e := (matrixEquiv (normalized I A)).trans (coords m K)
  let a := fun z : Fin m → K => fun i => mixedEmbedding K (z i)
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

local instance (v : InfinitePlace K) : MeasurableSpace (Matrix (Fin m) (Fin m) v.Completion) :=
  inferInstanceAs (MeasurableSpace (Fin m → Fin m → v.Completion))
local instance (v : InfinitePlace K) : BorelSpace (Matrix (Fin m) (Fin m) v.Completion) :=
  inferInstanceAs (BorelSpace (Fin m → Fin m → v.Completion))

omit [NeZero m] in
theorem vector_measurable (I : Ideals m K) (z : Fin m → K) :
    Measurable (fun A : RegularMatrix m K => vector I A z) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Space m K) := Pi.borelSpace
  have hm : Measurable (fun A : RegularMatrix m K => scale I A) := by
    have hdet (v : InfinitePlace K) : Measurable (fun A : RegularMatrix m K => (A.val v).det) := by
      have hd : Continuous (fun M : Matrix (Fin m) (Fin m) v.Completion => M.det) := continuous_id.matrix_det
      exact hd.measurable.comp ((measurable_pi_apply v).comp measurable_subtype_coe)
    unfold scale volumeFactor modulus
    exact (Real.continuous_rpow_const (by positivity)).measurable.comp
      ((Finset.measurable_prod _ fun v _ => (hdet v).norm.pow_const _).mul measurable_const).inv
  have hp (v : InfinitePlace K) : Measurable (fun A : RegularMatrix m K =>
      quarticArchReal v (scale I A)) :=
    (quarticArchReal_isometry v).continuous.measurable.comp hm
  have hf (i j : Fin m) : Measurable (fun A : RegularMatrix m K => mixedMatrix (normalized I A).val i j) := by
    simp only [mixedMatrix,InfiniteAdeleRing.ringEquiv_mixedSpace_apply,normalized,Matrix.smul_apply,
      smul_eq_mul]
    apply Measurable.prodMk
    · exact Measurable.of_eval fun v => (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.measurable.comp
        ((hp v.val).mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          ((measurable_pi_apply v.val).comp measurable_subtype_coe))))
    · exact Measurable.of_eval fun v => (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.measurable.comp
        ((hp v.val).mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          ((measurable_pi_apply v.val).comp measurable_subtype_coe))))
  apply (coords m K).continuous.measurable.comp
  apply Measurable.of_eval
  intro i
  change Measurable (fun A : RegularMatrix m K =>
    ∑ j, mixedMatrix (normalized I A).val i j * mixedEmbedding K (z j))
  exact Finset.measurable_sum _ fun j _ => (hf i j).mul measurable_const

section Pushforward

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
    (I : X → Ideals m K) (A : X → RegularMatrix m K)

def admitted : Set (X × RationalVectors m K) :=
  {p | ∀ i, p.2.val i ∈ (I p.1 i).val}

theorem vector_pushforward
    [MeasurableSpace (RationalVectors m K)]
    [Countable (RationalVectors m K)]
    (ha : MeasurableSet (admitted I))
    (hp : Measurable (fun p : X × RationalVectors m K =>
      vector (I p.1) (A p.1) p.2.val))
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (he : Measure.map (fun p : X × RationalVectors m K =>
      vector (I p.1) (A p.1) p.2.val) ((μ.prod Measure.count).restrict (admitted I)) = C • volume) :
    μ univ = C := by
  have hb : ∀ᵐ x ∂μ, BijOn (fun z : RationalVectors m K => vector (I x) (A x) z.val)
      {z | ∀ i, z.val i ∈ (I x i).val} ((moved (I x) (normalized (I x) (A x)) : Set _) \ {0}) :=
    Filter.Eventually.of_forall fun x => vector_bijOn (I x) (A x)
  let : Nonempty (Index m K) := Fin.pos_iff_nonempty.mp (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne m)) finrank_pos)
  exact CubicWeilValue.volume_of_pushforward μ
    (fun x => moved (I x) (normalized (I x) (A x)))
    (Filter.Eventually.of_forall fun x => normalized_covolume _ _)
    ha hp hb C hC he

end Pushforward

end SelmerRank.HigherWeilLattice

