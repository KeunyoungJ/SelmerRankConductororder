import SelmerRank.QuadraticExtension

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical

namespace SelmerRank
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    (d : Fˣ) (r : E) (hr : r^2=algebraMap F E (d:F))
    (hgen : Algebra.adjoin F ({r}:Set E)=⊤)

def primitiveQuadraticHom (h : ∀ t : F, t^2 ≠ (d:F)) :
    QuadraticField d h →ₐ[F] E :=
  AdjoinRoot.liftAlgHom (quadraticPolynomial d) (Algebra.ofId F E) r
    (by rw [quadraticPolynomial,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]; exact hr)

omit [CharZero F] in
theorem primitiveQuadraticHom_root (h : ∀ t : F, t^2 ≠ (d:F)) :
    primitiveQuadraticHom d r hr h (quadraticRoot d h) = r :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

omit [CharZero F] in
include hgen in
theorem primitiveQuadraticHom_surjective (h : ∀ t : F, t^2 ≠ (d:F)) :
    Function.Surjective (primitiveQuadraticHom d r hr h) := by
  rw [← AlgHom.range_eq_top]
  apply top_unique
  rw [← hgen]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    ⟨quadraticRoot d h,primitiveQuadraticHom_root d r hr h⟩)

def primitiveQuadraticEquiv (h : ∀ t : F, t^2 ≠ (d:F)) : QuadraticField d h ≃ₐ[F] E :=
  AlgEquiv.ofBijective (primitiveQuadraticHom d r hr h)
    ⟨(primitiveQuadraticHom d r hr h).injective,primitiveQuadraticHom_surjective d r hr hgen h⟩

omit [CharZero F] in
include hgen hr in
theorem primitiveQuadratic_split_surjective (t : F) (ht : t^2=(d:F)) :
    Function.Surjective (algebraMap F E) := by
  have he : r=algebraMap F E t ∨ r= -algebraMap F E t :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hr,← map_pow,ht])
  change Function.Surjective (Algebra.ofId F E)
  rw [← AlgHom.range_eq_top]
  apply top_unique
  rw [← hgen]
  apply Algebra.adjoin_le
  refine Set.singleton_subset_iff.mpr ?_
  rcases he with he|he
  · exact ⟨t,he.symm⟩
  · exact ⟨-t,(map_neg (algebraMap F E) t).trans he.symm⟩

def primitiveQuadraticSplitEquiv (t : F) (ht : t^2=(d:F)) : F ≃ₐ[F] E :=
  AlgEquiv.ofBijective (Algebra.ofId F E)
    ⟨(algebraMap F E).injective,primitiveQuadratic_split_surjective d r hr hgen t ht⟩

end SelmerRank
