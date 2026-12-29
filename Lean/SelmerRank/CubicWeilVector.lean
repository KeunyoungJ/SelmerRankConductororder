import SelmerRank.CubicWeilNormalize
import SelmerRank.CubicWeilSlices

/-! The normalized vector is unchanged by an arrow between two tuples
of coordinate ideals. The local matrix action and the ideal covolume
enter with reciprocal determinant factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.CubicWeilUnfold

variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

abbrev Coordinates (K : Type) [Field K] [NumberField K] := CubicWeilValue.Index K → ℝ

def finiteNorm (A : Ideals 3 K) := ∏ i, CubicWeilFinite.norm (A i)

def covol (K : Type) [Field K] [NumberField K] := ZLattice.covolume (mixedEmbedding.integerLattice K)

def dilation (K : Type) [Field K] [NumberField K] (d : ℝ) : ℝ := d⁻¹ ^ (1 / (3 * (Module.finrank ℚ K : ℝ)))

def weight (A : Ideals 3 K) (G : Arch 3 K) : ℝ :=
  (finiteNorm A * covol K ^ 3) * modulus G

def image (G : Arch 3 K) (z : Fin 3 → K) : ArchVector K 3 :=
  fun v => (Matrix.of (G v)).mulVec (fun i => algebraMap K v.Completion (z i))

def position (A : Ideals 3 K) (z : Fin 3 → K) (G : Arch 3 K) : Coordinates K :=
  dilation (K:=K) (weight A G) •
    CubicWeilLattice.coords K ((CubicWeilLattice.tupleEquiv K).symm (image G z))

def test (B : Set (Coordinates K)) (A : Ideals 3 K) (z : Fin 3 → K)
    (G : Arch 3 K) : ℝ≥0∞ :=
  (window A 1 ∩ position A z ⁻¹' B).indicator (fun _ => 1) G

theorem modulus_right (g : GL (Fin 3) K) (G : Arch 3 K) :
    modulus (right g G) = modulus G * |(Algebra.norm ℚ g.val.det : ℝ)| := by
  rw [← Rat.cast_abs,← InfiniteAdeleRing.coe_norm_eq_abs_norm,InfiniteAdeleRing.norm_def,modulus,modulus,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  change ‖(Matrix.of (G v) * (GeneralLinearGroup.map (algebraMap K v.Completion) g).val).det‖ ^ _ =
    _ * ‖algebraMap K v.Completion g.val.det‖ ^ _
  rw [Matrix.det_mul, norm_mul,mul_pow]
  exact congrArg (fun y : v.Completion => ‖(Matrix.of (G v)).det‖ ^ v.mult * ‖y‖ ^ v.mult)
    ((algebraMap K v.Completion).map_det _).symm

theorem image_right (g : GL (Fin 3) K) (G : Arch 3 K) (z : Fin 3 → K) :
    image (right g G) z = image G (g.val *ᵥ z) := by
  funext v
  change (Matrix.of (G v) * (GeneralLinearGroup.map (algebraMap K v.Completion) g).val).mulVec _ = _
  rw [← Matrix.mulVec_mulVec]
  apply congrArg (Matrix.of (G v)).mulVec
  funext i
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul]
  exact Finset.sum_congr rfl fun j _ => rfl

theorem factor_right {A B : Ideals 3 K} {g : GL (Fin 3) K} (h : Arrow A B g) (G : Arch 3 K) :
    finiteNorm B * modulus (right g G) = finiteNorm A * modulus G := by
  rw [modulus_right,finiteNorm,finiteNorm,← h.norm]
  ac_rfl

theorem test_invariant (B : Set (Coordinates K)) (A D : Ideals 3 K) (g : GL (Fin 3) K)
    (z : Fin 3 → K) (G : Arch 3 K) (h : Arrow A D g) :
    test B A (g.val *ᵥ z) G = test B D z (right g G) := by
  have hw : weight D (right g G) = weight A G := by
    unfold weight
    rw [mul_right_comm, factor_right h, mul_right_comm]
  have hp : position D z (right g G) = position A (g.val *ᵥ z) G := by
    rw [position,position,hw,image_right]
  have he : right g G ∈ window D 1 ↔ G ∈ window A 1 := by
    simp only [window,mem_ofPred_eq,one_mul]
    exact (factor_right h G) ▸ Iff.rfl
  simp only [test,indicator,mem_inter_iff,mem_preimage,he,hp]

theorem position_eq (A : Ideals 3 K) (G : Arch 3 K) (h : Regular G) (z : Fin 3 → K) :
    position A z G = CubicWeilLattice.vector A ⟨fun v => Matrix.of (G v),h⟩ z := by
  let H : CubicWeilLattice.RegularMatrix K := ⟨fun v => Matrix.of (G v),h⟩
  have hs : dilation K (weight A G) = CubicWeilLattice.scale A H := by
    rw [CubicWeilLattice.scale,CubicWeilLattice.volumeFactor,CubicWeilLattice.lattice_covolume,
      weight,mul_comm (CubicWeilLattice.modulus H.val)]
    rfl
  rw [position,hs,← map_smul]
  apply congrArg (CubicWeilLattice.coords K)
  apply (CubicWeilLattice.tupleEquiv K).injective
  change _ = CubicWeilLattice.tupleEquiv K
    (CubicWeilLattice.operator (CubicWeilLattice.normalized A H).val
      (fun i => mixedEmbedding K (z i)))
  rw [CubicWeilLattice.operator_apply]
  funext v i
  change mixedTuple (CubicWeilLattice.scale A H •
    (CubicWeilLattice.tupleEquiv K).symm (image G z) i) v = _
  have he (x : mixedSpace K) (c : ℝ) : mixedTuple (c • x) v = quarticArchReal v c * mixedTuple x v := by
    apply (Completion.extensionEmbedding v).injective
    rw [map_mul, mixedTuple,mixedTuple,archCompletionOfMixed_apply,archCompletionOfMixed_apply,
      map_smul]
    rw [show Completion.extensionEmbedding v (quarticArchReal v c) = (c:ℂ) from by
      unfold quarticArchReal
      split
      · rename_i hv
        rw [← Completion.extensionEmbeddingOfIsReal_apply hv]
        exact congrArg Complex.ofReal ((Completion.ringEquivRealOfIsReal hv).apply_symm_apply _)
      · rename_i hv
        exact (Completion.ringEquivComplexOfIsComplex ((v.isReal_or_isComplex).resolve_left hv)).apply_symm_apply _]
    exact Complex.real_smul
  rw [he]
  change _ = (quarticArchReal v (CubicWeilLattice.scale A H) • Matrix.of (G v)).mulVec
    (fun j => mixedTuple (mixedEmbedding K (z j)) v) i
  rw [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  simp_rw [mixedTuple,archCompletionOfMixed_rational]
  exact congrArg (_ * ·) (congrFun (congrFun ((CubicWeilLattice.tupleEquiv K).apply_symm_apply (image G z)) v) i)

theorem position_measurable (A : Ideals 3 K) (z : Fin 3 → K) : Measurable (position A z) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (CubicWeilLattice.Space K) := Pi.borelSpace
  have hm : Measurable (fun G => dilation K (weight A G)) :=
    (Real.continuous_rpow_const (by positivity)).measurable.comp
      (measurable_const.mul modulus_measurable).inv
  have hi : Measurable (fun G => image G z) := by
    apply Measurable.of_eval
    intro v
    apply Measurable.of_eval
    intro i
    change Measurable (fun G : Arch 3 K => ∑ j, G v i j * algebraMap K v.Completion (z j))
    fun_prop
  have h : Measurable (CubicWeilLattice.tupleEquiv K).symm := by
    apply Measurable.of_eval
    intro i
    simp only [CubicWeilLattice.tupleEquiv,Equiv.coe_fn_symm_mk,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    apply Measurable.prodMk
    · exact Measurable.of_eval fun v => (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val))
    · exact Measurable.of_eval fun v => (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val))
  exact hm.smul ((CubicWeilLattice.coords K).continuous.measurable.comp (h.comp hi))

theorem test_measurable {B : Set (Coordinates K)} (hB : MeasurableSet B) (A : Ideals 3 K)
    (z : Fin 3 → K) : Measurable (test B A z) :=
  measurable_const.indicator ((window_measurable A 1).inter (hB.preimage (position_measurable A z)))

end SelmerRank.CubicWeilUnfold
