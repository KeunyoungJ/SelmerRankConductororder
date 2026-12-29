import SelmerRank.CubicWeilValue
import SelmerRank.CubicArchResidueDiscrepancy
import SelmerRank.QuarticArchMixedHaar
import SelmerRank.QuarticArchChartJacobian
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing

/-! Lattices for the first-column integral. The three coordinate ideals
can have independent classes. The covolume is computed before applying
the archimedean matrix and its scalar normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module Module.Free Set
open SelmerRank.QuarticArchChart SelmerRank.QuarticPoint
open scoped Classical NumberField ENNReal MatrixGroups Topology

namespace SelmerRank.CubicWeilLattice
variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] completionProper completionCharZero mixedPlaceVolume_haar

abbrev Ideals (K : Type) [Field K] [NumberField K] := Fin 3 → (NFFractionalIdeal K)ˣ
abbrev Space (K : Type) [Field K] [NumberField K] := Fin 3 → mixedSpace K

def lattice (I : Ideals K) : Submodule ℤ (Space K) :=
  Submodule.pi univ (fun i => idealLattice K (I i))

def basis (I : Ideals K) : Basis (Σ i : Fin 3, ChooseBasisIndex ℤ (I i)) ℝ (Space K) :=
  Pi.basis (fun i => fractionalIdealLatticeBasis K (I i))

theorem basis_span (I : Ideals K) :
    Submodule.span ℤ (range (basis I)) = lattice I := by
  ext x
  rw [lattice,Submodule.mem_pi,Basis.mem_span_iff_repr_mem]
  simp only [Set.mem_univ, true_implies]
  simp_rw [← span_idealLatticeBasis,Basis.mem_span_iff_repr_mem]
  simp only [basis,Sigma.forall,Pi.basis_repr]

instance lattice_discrete (I : Ideals K) : DiscreteTopology (lattice I) := by
  rw [←basis_span]
  infer_instance

instance lattice_isZLattice (I : Ideals K) : IsZLattice ℝ (lattice I) := by
  constructor
  rw [←basis_span]
  exact ZSpan.span_top _

theorem lattice_mem (I : Ideals K) (x : Space K) :
    x ∈ lattice I ↔ ∃ a : Fin 3 → K, (∀ i, a i ∈ (I i).val) ∧
      (fun i => mixedEmbedding K (a i)) = x := by
  rw [lattice,Submodule.mem_pi]
  simp only [Set.mem_univ,true_implies,mem_idealLattice]
  constructor
  · intro h
    choose a ha he using h
    exact ⟨a,ha,funext he⟩
  · rintro ⟨a,ha,rfl⟩ i
    exact ⟨a i,ha i,rfl⟩

theorem lattice_covolume (I : Ideals K) :
    ZLattice.covolume (lattice I) =
      (∏ i, (FractionalIdeal.absNorm (I i).val:ℝ)) *
        ZLattice.covolume (mixedEmbedding.integerLattice K)^3 := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : BorelSpace (Space K) := Pi.borelSpace
  let : Measure.IsAddHaarMeasure (volume : Measure (Space K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure (mixedSpace K)))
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
  have hv (i : Fin 3) : (volume (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K
      (I i)))).toReal = (FractionalIdeal.absNorm (I i).val:ℝ)*ZLattice.covolume (mixedEmbedding.integerLattice K) := by
    rw [← Measure.real_def,← ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (fundamentalDomain_idealLattice K (I i)),idealLattice_covolume]
  simp_rw [hv]
  rw [Finset.prod_mul_distrib]
  simp

abbrev VecIndex (K : Type) [Field K] [NumberField K] := Σ _ : Fin 3, index K

def std (K : Type) [Field K] [NumberField K] :
    Basis (VecIndex K) ℝ (Space K) := Pi.basis (fun _ => stdBasis K)

def coords (K : Type) [Field K] [NumberField K] :
    Space K ≃L[ℝ] (CubicWeilValue.Index K → ℝ) :=
  ((std K).reindex (Fintype.equivFinOfCardEq (by
    simp only [VecIndex,Fintype.card_sigma,archCoordinates_index_card,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl))).equivFunL

theorem std_volume : volume (ZSpan.fundamentalDomain (std K)) = 1 := by
  have he : ZSpan.fundamentalDomain (std K) =
      Set.pi univ (fun _ : Fin 3 => ZSpan.fundamentalDomain (stdBasis K)) := by
    ext x
    rw [ZSpan.mem_fundamentalDomain,Set.mem_pi]
    simp only [std,Sigma.forall,Pi.basis_repr,Set.mem_univ,true_implies,ZSpan.mem_fundamentalDomain]
  rw [he,volume_pi_pi]
  simp [volume_fundamentalDomain_stdBasis]

theorem coords_measurePreserving : MeasurePreserving (coords K) volume volume := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Space K) := Pi.borelSpace
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Space K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure (mixedSpace K)))
  refine ⟨(coords K).continuous.measurable,?_⟩
  have he : (std K).addHaar = (volume : Measure (Space K)) := by
    rw [Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
      ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (std K) volume),std_volume]
  rw [← he,Basis.map_addHaar]
  have hb : (std K).map (coords K).toLinearEquiv =
      (Pi.basisFun ℝ (CubicWeilValue.Index K)).reindex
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

def tupleEquiv (K : Type) [Field K] [NumberField K] :
    Space K ≃ ArchVector K 3 where
  toFun := mixedVector 3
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

theorem tupleEquiv_mul (x : mixedSpace K) (v : InfinitePlace K) :
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x v = mixedTuple x v := by
  have h := (tupleEquiv K).left_inv (fun _ => x)
  have e := congrFun h 0
  exact congrFun (congrArg (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm e) v |>.symm.trans
    (congrFun ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm_apply_apply _) v)

theorem tupleEquiv_map : Measure.map (tupleEquiv K) volume =
    archVectorHaar (K:=K) mixedPlaceVolume 3 := mixedVector_map 3

section Local

variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace F] [LocallyCompactSpace E]

variable {m : ℕ}

abbrev vectorMeasure (μ : Measure F) := Measure.pi (fun _ : Fin m => μ)

theorem transfer_matrix (e : F ≃+* E) (he : Isometry e) (μ : Measure F)
    [μ.IsAddHaarMeasure] (A : Matrix (Fin m) (Fin m) F) (d : ℕ)
    (h : Measure.map (A.map e.toRingHom).mulVec (vectorMeasure (μ.map e)) =
      ENNReal.ofReal (‖(A.map e.toRingHom).det‖⁻¹ ^ d) • vectorMeasure (μ.map e)) :
    Measure.map A.mulVec (vectorMeasure μ) =
      ENNReal.ofReal (‖A.det‖⁻¹ ^ d) • vectorMeasure μ := by
  let f := fun (x : Fin m → F) i => e (x i)
  have hf : Continuous f := continuous_pi fun i => he.continuous.comp (continuous_apply i)
  have hi : Function.Injective f := fun _ _ h => funext fun i => e.injective (congrFun h i)
  let : (μ.map e).IsAddHaarMeasure := coords_haar e he μ
  have hp : Measure.map f (vectorMeasure μ) = vectorMeasure (μ.map e) :=
    Measure.pi_map_pi (μ:=fun _ : Fin m => μ) (f:=fun _ => e)
      (fun _ => he.continuous.measurable.aemeasurable)
  have ha : f ∘ A.mulVec = (A.map e.toRingHom).mulVec ∘ f := by
    funext x i
    simp [f,Matrix.mulVec,dotProduct,map_sum]
  rw [← hp, Measure.map_map (by fun_prop) hf.measurable, ← ha,
    ← Measure.map_map hf.measurable (by fun_prop), show (A.map e.toRingHom).det = e A.det from (e.toRingHom.map_det A).symm,
    he.norm_map_of_map_zero (map_zero e), ← Measure.map_smul _ hf.measurable.aemeasurable] at h
  exact (hf.measurable.measurableEmbedding hi).map_injective h

theorem real_matrix (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0) :
    Measure.map A.mulVec (vectorMeasure μ) = ENNReal.ofReal (‖A.det‖⁻¹ ^ 1) • vectorMeasure μ := by
  have h : (Matrix.toLin' A).det ≠ 0 := by rw [LinearMap.det_toLin']; exact hA
  have h' := Measure.map_linearMap_addHaar_eq_smul_addHaar (vectorMeasure μ) h
  rw [LinearMap.det_toLin',abs_inv,← Real.norm_eq_abs,← pow_one ‖A.det‖⁻¹] at h'
  exact h'

theorem complex_matrix (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.det ≠ 0) :
    Measure.map A.mulVec (vectorMeasure μ) = ENNReal.ofReal (‖A.det‖⁻¹ ^ 2) • vectorMeasure μ := by
  let L := (Matrix.toLin' A).toContinuousLinearMap
  have hd : (L.restrictScalars ℝ).det = ‖A.det‖^2 := by
    rw [complexContinuousLinearMap_realDet]
    exact congrArg (fun t : ℂ => ‖t‖^2) (LinearMap.det_toLin' A)
  have h : (L.restrictScalars ℝ).det ≠ 0 := by rw [hd]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hA)
  have h' := Measure.map_linearMap_addHaar_eq_smul_addHaar (vectorMeasure μ) h
  rw [show (L.restrictScalars ℝ).toLinearMap.det = _ from hd, abs_of_nonneg (by positivity),← inv_pow] at h'
  exact h'

end Local

omit [NumberField K] in
theorem place_matrix {m : ℕ} (v : InfinitePlace K) (A : Matrix (Fin m) (Fin m) v.Completion)
    (hA : A.det ≠ 0) :
    Measure.map A.mulVec (vectorMeasure (mixedPlaceVolume v)) =
      ENNReal.ofReal (‖A.det‖⁻¹ ^ v.mult) • vectorMeasure (mixedPlaceVolume v) := by
  rcases v.isReal_or_isComplex with hr|hc
  · let e := Completion.ringEquivRealOfIsReal hr
    have he : Isometry e := (Completion.isometryEquivRealOfIsReal hr).isometry_toFun
    let : ((mixedPlaceVolume v).map e).IsAddHaarMeasure := coords_haar e he _
    rw [hr.mult_eq_one]
    apply transfer_matrix e he
    exact real_matrix _ _ ((e.toRingHom.map_det A).symm.trans_ne
      ((map_ne_zero_iff _ e.injective).mpr hA))
  · let e := Completion.ringEquivComplexOfIsComplex hc
    have he : Isometry e := (Completion.isometryEquivComplexOfIsComplex hc).isometry_toFun
    let : ((mixedPlaceVolume v).map e).IsAddHaarMeasure := coords_haar e he _
    rw [hc.mult_eq_two]
    apply transfer_matrix e he
    exact complex_matrix _ _ ((e.toRingHom.map_det A).symm.trans_ne
      ((map_ne_zero_iff _ e.injective).mpr hA))

abbrev Matrices (K : Type) [Field K] := ∀ v : InfinitePlace K, Matrix (Fin 3) (Fin 3) v.Completion

def act (A : Matrices K) (x : ArchVector K 3) : ArchVector K 3 :=
  fun v => (A v).mulVec (x v)

def modulus (A : Matrices K) : ℝ := ∏ v, ‖(A v).det‖ ^ v.mult

theorem modulus_pos (A : Matrices K) (h : ∀ v, (A v).det ≠ 0) : 0 < modulus A :=
  Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.mpr (h v)) _

theorem act_map (A : Matrices K) (h : ∀ v, (A v).det ≠ 0) :
    Measure.map (act A) (archVectorHaar mixedPlaceVolume 3) =
      ENNReal.ofReal (modulus A)⁻¹ • archVectorHaar mixedPlaceVolume 3 := by
  let μ := fun v : InfinitePlace K => vectorMeasure (m:=3) (mixedPlaceVolume v)
  have hm (v : InfinitePlace K) : Measurable (A v).mulVec := by
    change Measurable (fun (x : Fin 3 → v.Completion) i => ∑ j, A v i j * x j)
    fun_prop
  have he := pi_map_scaled μ μ (fun v => (A v).mulVec) hm
    (fun v => ENNReal.ofReal (‖(A v).det‖⁻¹ ^ v.mult))
    (fun _ => ENNReal.ofReal_ne_top) (fun v => place_matrix v _ (h v))
  simp_rw [inv_pow] at he
  rw [modulus, ← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg]
  · exact he
  · exact fun _ _ => by positivity

end SelmerRank.CubicWeilLattice
