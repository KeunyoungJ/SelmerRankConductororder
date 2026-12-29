import SelmerRank.HigherOrrProjectiveCompact
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Row Gram–Schmidt over real and complex completions. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix NumberField NumberField.InfinitePlace Module InnerProductSpace
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel
attribute [local instance] QuarticPGLChart.completionNormed
variable {n : ℕ} {F : Type} [RCLike F]

theorem orr_gram_factor (M : Matrix (Fin n) (Fin n) F) :
    ∃ L C : Matrix (Fin n) (Fin n) F, L.IsLowerTriangular ∧
      C ∈ Matrix.unitaryGroup (Fin n) F ∧ M = L*C := by
  let f : Fin n → EuclideanSpace F (Fin n) := fun i => WithLp.toLp 2 (M i)
  have h : finrank F (EuclideanSpace F (Fin n)) = Fintype.card (Fin n) := by simp
  let b := gramSchmidtOrthonormalBasis h f
  let a := EuclideanSpace.basisFun (Fin n) F
  refine ⟨(b.toBasis.toMatrix f)ᵀ,(a.toBasis.toMatrix b)ᵀ,?_,?_,?_⟩
  · intro i j hij
    exact gramSchmidtOrthonormalBasis_inv_triangular' h f hij
  · exact Matrix.transpose_mem_unitaryGroup_iff.mpr (a.toMatrix_orthonormalBasis_mem_unitary b)
  · rw [←Matrix.transpose_mul]
    change M = (a.toBasis.toMatrix b.toBasis * b.toBasis.toMatrix f)ᵀ
    rw [Basis.toMatrix_mul_toMatrix a.toBasis b.toBasis f]
    apply Matrix.ext
    intro i j
    exact (EuclideanSpace.basisFun_repr _ _ (f i) j).symm

theorem orr_gram_transport {E : Type} [Field E] (e : E ≃+* F) (j : E →+* ℂ)
    (h : ∀ x, j (e.symm (star x)) = star (j (e.symm x))) (M : Matrix (Fin n) (Fin n) E) :
    ∃ L C : Matrix (Fin n) (Fin n) E, L.IsLowerTriangular ∧
      j.mapMatrix C ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ M = L*C := by
  obtain ⟨L,C,hL,hC,he⟩ := orr_gram_factor (e.toRingHom.mapMatrix M)
  let f : Matrix (Fin n) (Fin n) F →+* Matrix (Fin n) (Fin n) E := e.symm.toRingHom.mapMatrix
  refine ⟨f L,f C,?_,?_,?_⟩
  · intro i k hik
    change e.symm (L i k) = 0
    rw [show L i k = 0 from hL hik,map_zero]
  · let g := j.mapMatrix.comp f
    have hg : g (star C) = star (g C) := by
      apply Matrix.ext
      intro i k
      exact h (C k i)
    rw [Matrix.mem_unitaryGroup_iff]
    change g C * star (g C) = 1
    rw [←hg,←map_mul,Matrix.mem_unitaryGroup_iff.mp hC,map_one]
  · rw [←map_mul,←he]
    apply Matrix.ext
    intro i k
    exact (e.symm_apply_apply _).symm


variable {K : Type} [Field K] (v : InfinitePlace K)

theorem orr_completion_gram (M : Matrix (Fin n) (Fin n) v.Completion) :
    ∃ L C : Matrix (Fin n) (Fin n) v.Completion, L.IsLowerTriangular ∧
      (Completion.extensionEmbedding v).mapMatrix C ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ M = L*C := by
  rcases v.isReal_or_isComplex with hv|hv
  · apply orr_gram_transport (Completion.ringEquivRealOfIsReal hv)
    intro x
    rw [←Completion.extensionEmbeddingOfIsReal_apply hv,←Completion.extensionEmbeddingOfIsReal_apply hv]
    change ((Completion.ringEquivRealOfIsReal hv) _ : ℂ) = star ((Completion.ringEquivRealOfIsReal hv) _ : ℂ)
    rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
    simp
  · apply orr_gram_transport (Completion.ringEquivComplexOfIsComplex hv)
    intro x
    change (Completion.ringEquivComplexOfIsComplex hv) _ = star ((Completion.ringEquivComplexOfIsComplex hv) _)
    rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]


theorem orr_gram_special (M : Matrix (Fin (n+1)) (Fin (n+1)) v.Completion) :
    ∃ L : Matrix (Fin (n+1)) (Fin (n+1)) v.Completion, ∃ C : GL (Fin (n+1)) v.Completion,
      L.IsLowerTriangular ∧ C ∈ orrUnitaryGroup v (n+1) ∧
      GeneralLinearGroup.det C = 1 ∧ M = L * C.val := by
  obtain ⟨L,U,hL,hU,he⟩ := orr_completion_gram v M
  have hn : U.det ≠ 0 := by
    have h := (Matrix.det_of_mem_unitary hU).1
    rw [← RingHom.map_det] at h
    intro hz
    rw [hz,map_zero,mul_zero] at h
    exact zero_ne_one h
  let C := GeneralLinearGroup.mkOfDetNeZero U hn
  have hc : C ∈ orrUnitaryGroup v (n+1) := (orr_unitary_mem _ _ _).mpr hU
  let t := GeneralLinearGroup.det C
  have ht : ‖t.val‖ = 1 := unitary_det_norm v C hc
  have h₀ : phaseBlock n t⁻¹ ∈ orrUnitaryGroup v (n+1) := by
    apply orr_phase_mem
    rw [Units.val_inv_eq_inv_val,norm_inv,ht,inv_one]
  refine ⟨L * (phaseBlock n t).val,phaseBlock n t⁻¹ * C,?_,mul_mem h₀ hc,?_,?_⟩
  · exact hL.mul (lower_diagonal (fun i => if i = 0 then t.val else 1) (fun i => by split <;> simp))
  · rw [map_mul,phase_block_det]
    exact inv_mul_cancel t
  · have hp : phaseBlock n t * phaseBlock n t⁻¹ = 1 := by
      apply Units.ext
      change diagonal (fun i : Fin (n+1) => if i = 0 then t.val else 1) *
        diagonal (fun i : Fin (n+1) => if i = 0 then (t⁻¹).val else 1) = 1
      rw [diagonal_mul_diagonal,← diagonal_one]
      congr 1
      funext i
      split <;> simp
    rw [Units.val_mul,mul_assoc,←mul_assoc (phaseBlock n t).val,←Units.val_mul,hp,
      Units.val_one,one_mul]
    exact he

end SelmerRank.HigherRecord
