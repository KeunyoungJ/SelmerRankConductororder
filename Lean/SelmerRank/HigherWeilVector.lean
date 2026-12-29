import SelmerRank.HigherWeilLattice
import SelmerRank.CubicWeilVector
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

namespace SelmerRank.HigherWeilUnfold
open CubicWeilUnfold (Arch Regular right modulus window modulus_measurable window_measurable covol)

variable {m : ℕ} {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

abbrev Coordinates (m : ℕ) (K : Type) [Field K] [NumberField K] := HigherWeilLattice.Index m K → ℝ

def finiteNorm (A : Ideals m K) := ∏ i, CubicWeilFinite.norm (A i)

def dilation (m : ℕ) (K : Type) [Field K] [NumberField K] (d : ℝ) : ℝ := d⁻¹ ^ (1 / ((m:ℝ) * (Module.finrank ℚ K : ℝ)))

def weight (A : Ideals m K) (G : Arch m K) : ℝ :=
  (finiteNorm A * covol K ^ m) * modulus G

def image (G : Arch m K) (z : Fin m → K) : ArchVector K m :=
  fun v => (Matrix.of (G v)).mulVec (fun i => algebraMap K v.Completion (z i))

def position (A : Ideals m K) (z : Fin m → K) (G : Arch m K) : Coordinates m K :=
  dilation m K (weight A G) •
    HigherWeilLattice.coords m K ((HigherWeilLattice.tupleEquiv m K).symm (image G z))

def test (B : Set (Coordinates m K)) (A : Ideals m K) (z : Fin m → K)
    (G : Arch m K) : ℝ≥0∞ :=
  (window A 1 ∩ position A z ⁻¹' B).indicator (fun _ => 1) G

theorem modulus_right (g : GL (Fin m) K) (G : Arch m K) :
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

theorem image_right (g : GL (Fin m) K) (G : Arch m K) (z : Fin m → K) :
    image (right g G) z = image G (g.val *ᵥ z) := by
  funext v
  change (Matrix.of (G v) * (GeneralLinearGroup.map (algebraMap K v.Completion) g).val).mulVec _ = _
  rw [← Matrix.mulVec_mulVec]
  apply congrArg (Matrix.of (G v)).mulVec
  funext i
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul]
  exact Finset.sum_congr rfl fun j _ => rfl

theorem factor_right {A B : Ideals m K} {g : GL (Fin m) K} (h : Arrow A B g) (G : Arch m K) :
    finiteNorm B * modulus (right g G) = finiteNorm A * modulus G := by
  rw [modulus_right,finiteNorm,finiteNorm,← h.norm]
  ac_rfl

theorem test_invariant (B : Set (Coordinates m K)) (A D : Ideals m K) (g : GL (Fin m) K)
    (z : Fin m → K) (G : Arch m K) (h : Arrow A D g) :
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

theorem position_eq (A : Ideals m K) (G : Arch m K) (h : Regular G) (z : Fin m → K) :
    position A z G = HigherWeilLattice.vector A ⟨fun v => Matrix.of (G v),h⟩ z := by
  let H : HigherWeilLattice.RegularMatrix m K := ⟨fun v => Matrix.of (G v),h⟩
  have hs : dilation m K (weight A G) = HigherWeilLattice.scale A H := by
    rw [HigherWeilLattice.scale,HigherWeilLattice.volumeFactor,HigherWeilLattice.lattice_covolume,
      weight,mul_comm (HigherWeilLattice.modulus H.val)]
    rfl
  rw [position,hs,← map_smul]
  apply congrArg (HigherWeilLattice.coords m K)
  apply (HigherWeilLattice.tupleEquiv m K).injective
  change _ = HigherWeilLattice.tupleEquiv m K
    (HigherWeilLattice.operator (HigherWeilLattice.normalized A H).val
      (fun i => mixedEmbedding K (z i)))
  rw [HigherWeilLattice.operator_apply]
  funext v i
  change mixedTuple (HigherWeilLattice.scale A H •
    (HigherWeilLattice.tupleEquiv m K).symm (image G z) i) v = _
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
  change _ = (quarticArchReal v (HigherWeilLattice.scale A H) • Matrix.of (G v)).mulVec
    (fun j => mixedTuple (mixedEmbedding K (z j)) v) i
  rw [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  simp_rw [mixedTuple,archCompletionOfMixed_rational]
  exact congrArg (_ * ·) (congrFun (congrFun ((HigherWeilLattice.tupleEquiv m K).apply_symm_apply (image G z)) v) i)

theorem position_measurable (A : Ideals m K) (z : Fin m → K) : Measurable (position A z) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (HigherWeilLattice.Space m K) := Pi.borelSpace
  have hm : Measurable (fun G => dilation m K (weight A G)) :=
    (Real.continuous_rpow_const (by positivity)).measurable.comp
      (measurable_const.mul modulus_measurable).inv
  have hi : Measurable (fun G => image G z) := by
    apply Measurable.of_eval
    intro v
    apply Measurable.of_eval
    intro i
    change Measurable (fun G : Arch m K => ∑ j, G v i j * algebraMap K v.Completion (z j))
    fun_prop
  have h : Measurable (HigherWeilLattice.tupleEquiv m K).symm := by
    apply Measurable.of_eval
    intro i
    simp only [HigherWeilLattice.tupleEquiv,Equiv.coe_fn_symm_mk,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    apply Measurable.prodMk
    · exact Measurable.of_eval fun v => (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val))
    · exact Measurable.of_eval fun v => (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val))
  exact hm.smul ((HigherWeilLattice.coords m K).continuous.measurable.comp (h.comp hi))

theorem test_measurable {B : Set (Coordinates m K)} (hB : MeasurableSet B) (A : Ideals m K)
    (z : Fin m → K) : Measurable (test B A z) :=
  measurable_const.indicator ((window_measurable A 1).inter (hB.preimage (position_measurable A z)))

end SelmerRank.HigherWeilUnfold

