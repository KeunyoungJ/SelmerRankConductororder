import SelmerRank.LocalClosurePoints

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable {K L F E : Type} [Field K] [Field L] [Field F] [Field E]
    [Algebra K L] [Algebra K F] [Algebra F E] [Algebra L E]
    [Algebra K E] [IsScalarTower K F E] [IsScalarTower K L E]
    (a : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L)
    (e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure E)

/-- Choose the embedding at the base place by composing through the
given extension-place embedding and the two closure equivalences. -/
def coherentLocalEmbedding : AlgebraicClosure K →ₐ[K] AlgebraicClosure F :=
  (e.symm.toAlgHom.restrictScalars K).comp ((j.restrictScalars K).comp a.toAlgHom)

theorem coherentLocalEmbedding_comp :
    (e.toAlgHom.restrictScalars K).comp (coherentLocalEmbedding a e j) =
      (j.restrictScalars K).comp a.toAlgHom := by
  ext x
  change e (e.symm (j (a x))) = _
  exact e.apply_symm_apply _

theorem coherentLocalRestriction (σ : GaloisAut E) :
    restriction (coherentLocalEmbedding a e j) (restriction e.toAlgHom σ) =
      restriction a.toAlgHom (restriction j σ) := by
  rw [← restriction_comp_eq,coherentLocalEmbedding_comp,restriction_comp_eq]

end SelmerRank
