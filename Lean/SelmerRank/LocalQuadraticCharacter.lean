import SelmerRank.PrimitiveGaloisRestriction

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
open QuadraticTransfer
variable {K F E : Type} [Field K] [CharZero K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (d : Kˣ) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E) (r : E)

theorem localQuadraticCharacter_ker_iff (τ : GaloisAut F) :
    τ ∈ ((quadraticGaloisCharacter d).comp (restriction i)).ker ↔
      τ (i (geometricSquareRoot d)) = i (geometricSquareRoot d) := by
  change restriction i τ ∈ (quadraticGaloisCharacter d).ker ↔ _
  rw [quadraticGaloisCharacter_ker]
  constructor
  · intro h
    rw [← restriction_commutes,h]
  · intro h
    apply i.injective
    change i (restriction i τ (geometricSquareRoot d)) = i (geometricSquareRoot d)
    rwa [restriction_commutes]

omit [CharZero K] in
theorem primitiveGeometricRoot_square (hr : r^2 = algebraMap K E (d:K)) :
    (primitiveGeometricRoot e r)^2 = algebraMap K (AlgebraicClosure F) (d:K) := by
  apply e.injective
  rw [map_pow,primitiveGeometricRoot,e.apply_symm_apply,← map_pow,hr,
    ← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply K F (AlgebraicClosure F),
    e.commutes,← IsScalarTower.algebraMap_apply K F (AlgebraicClosure E)]

/-- The image of the local extension's absolute Galois group is the
kernel of the actual restricted global quadratic character. -/
theorem localQuadraticRestriction_ker (hr : r^2 = algebraMap K E (d:K))
    (hgen : Algebra.adjoin F ({r}:Set E) = ⊤) (τ : GaloisAut F) :
    (∃ σ : GaloisAut E, restriction e.toAlgHom σ = τ) ↔
      τ ∈ ((quadraticGaloisCharacter d).comp (restriction i)).ker := by
  rw [primitiveRestriction_exists e r hgen,localQuadraticCharacter_ker_iff]
  have hs : primitiveGeometricRoot e r = i (geometricSquareRoot d) ∨
      primitiveGeometricRoot e r = -i (geometricSquareRoot d) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [primitiveGeometricRoot_square d e r hr,← map_pow,geometricSquareRoot_sq,i.commutes]
  rcases hs with h|h
  · rw [h]
  · rw [h,map_neg,neg_inj]

theorem localQuadraticCharacter_nonsplit [CharZero F]
    (hd : ∀ x : F, x^2 ≠ algebraMap K F (d:K)) :
    ∃ τ : GaloisAut F, bit ((quadraticGaloisCharacter d).comp (restriction i)) τ = 1 := by
  by_contra! hh
  have he (τ : GaloisAut F) : τ (i (geometricSquareRoot d)) = i (geometricSquareRoot d) := by
    apply (localQuadraticCharacter_ker_iff d i τ).mp
    change bit ((quadraticGaloisCharacter d).comp (restriction i)) τ=0
    have ht : bit ((quadraticGaloisCharacter d).comp (restriction i)) τ=0 ∨
        bit ((quadraticGaloisCharacter d).comp (restriction i)) τ=1 := by
      generalize bit ((quadraticGaloisCharacter d).comp (restriction i)) τ = a
      revert a
      decide
    exact ht.resolve_right (hh τ)
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (i (geometricSquareRoot d))).mpr he
  apply hd x
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_pow,hx,← map_pow,geometricSquareRoot_sq,i.commutes,← IsScalarTower.algebraMap_apply]

theorem localQuadraticCharacter_split (x : F) (hx : x^2 = algebraMap K F (d:K))
    (τ : GaloisAut F) : bit ((quadraticGaloisCharacter d).comp (restriction i)) τ=0 := by
  apply (localQuadraticCharacter_ker_iff d i τ).mpr
  have he : i (geometricSquareRoot d) = algebraMap F (AlgebraicClosure F) x ∨
      i (geometricSquareRoot d) = -algebraMap F (AlgebraicClosure F) x := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,geometricSquareRoot_sq,i.commutes,← map_pow,hx,← IsScalarTower.algebraMap_apply]
  rcases he with he|he <;> rw [he]
  · exact τ.commutes _
  · rw [map_neg,τ.commutes]

end SelmerRank
