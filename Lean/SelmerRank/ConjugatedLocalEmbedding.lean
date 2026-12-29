import SelmerRank.CoherentLocalEmbedding

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

section ClosureTransport
variable {E E' : Type} [Field E] [Field E'] (β : E' ≃+* E)
local notation "b" => IsAlgClosure.equivOfEquiv (AlgebraicClosure E') (AlgebraicClosure E) β

/-- Conjugation transports a local Galois automorphism across a field
isomorphism and a compatible equivalence of algebraic closures. -/
def transportedLocalGaloisAut (g : GaloisAut E) : GaloisAut E' :=
  AlgEquiv.ofRingEquiv (f:=((b).trans g.toRingEquiv).trans (b).symm) (fun x => by
    change (b).symm (g (b (algebraMap E' (AlgebraicClosure E') x))) = _
    rw [IsAlgClosure.equivOfEquiv_algebraMap,g.commutes,
      IsAlgClosure.equivOfEquiv_symm_algebraMap,β.symm_apply_apply])

theorem transportedLocalGaloisAut_commutes (g : GaloisAut E) (x : AlgebraicClosure E') :
    b (transportedLocalGaloisAut β g x) = g (b x) := by
  change b ((b).symm (g (b x))) = _
  exact (b).apply_symm_apply _

end ClosureTransport

section Embedding
variable {K L E E' : Type} [Field K] [Field L] [Field E] [Field E']
    [Algebra K L] [Algebra L E] [Algebra L E']
    [Algebra K E] [Algebra K E'] [IsScalarTower K L E] [IsScalarTower K L E']
    (σ : L ≃ₐ[K] L) (α : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L)
    (hα : ∀ x : L, α (algebraMap L (AlgebraicClosure L) x) = algebraMap L _ (σ x))
    (β : E' ≃+* E)
    (hβ : ∀ x : L, β (algebraMap L E' x) = algebraMap L E (σ x))
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure E)

local notation "b" => IsAlgClosure.equivOfEquiv (AlgebraicClosure E') (AlgebraicClosure E) β

/-- An embedding at the conjugate place obtained by composing the
original embedding with the lifted field automorphism and the inverse
completion-closure equivalence. -/
def conjugatedLocalEmbedding : AlgebraicClosure L →ₐ[L] AlgebraicClosure E' where
  toRingHom := (b).symm.toRingHom.comp (j.toRingHom.comp α.toRingHom)
  commutes' x := by
    change (b).symm (j (α (algebraMap L (AlgebraicClosure L) x))) = _
    apply (b).injective
    rw [(b).apply_symm_apply,hα,j.commutes,IsScalarTower.algebraMap_apply L E (AlgebraicClosure E),
      IsScalarTower.algebraMap_apply L E' (AlgebraicClosure E'),
      IsAlgClosure.equivOfEquiv_algebraMap,hβ]

omit [Algebra K E] [Algebra K E'] [IsScalarTower K L E] [IsScalarTower K L E'] in
theorem conjugatedLocalEmbedding_comp (x : AlgebraicClosure L) :
    b (conjugatedLocalEmbedding σ α hα β hβ j x) = j (α x) := by
  change b ((b).symm (j (α x))) = _
  exact (b).apply_symm_apply _

omit [Algebra K E] [Algebra K E'] [IsScalarTower K L E] [IsScalarTower K L E'] in
theorem conjugatedLocalRestriction (g : GaloisAut E) (x : AlgebraicClosure L) :
    α (restriction (conjugatedLocalEmbedding σ α hα β hβ j) (transportedLocalGaloisAut β g) x) =
      restriction j g (α x) := by
  apply j.injective
  change j (α (restriction (conjugatedLocalEmbedding σ α hα β hβ j) (transportedLocalGaloisAut β g) x)) = j (restriction j g (α x))
  rw [restriction_commutes j,← conjugatedLocalEmbedding_comp σ α hα β hβ j,
    restriction_commutes,transportedLocalGaloisAut_commutes,conjugatedLocalEmbedding_comp]

/-- The completion-closure equivalence is linear over the original
global base, although it is semilinear over the extension. -/
def baseLinearClosureTransport : AlgebraicClosure E' ≃ₐ[K] AlgebraicClosure E :=
  AlgEquiv.ofRingEquiv (f:=b) (fun x => by
    rw [IsScalarTower.algebraMap_apply K L (AlgebraicClosure E'),
      IsScalarTower.algebraMap_apply K L (AlgebraicClosure E),
      IsScalarTower.algebraMap_apply L E' (AlgebraicClosure E'),
      IsScalarTower.algebraMap_apply L E (AlgebraicClosure E),
      IsAlgClosure.equivOfEquiv_algebraMap,hβ,σ.commutes])

end Embedding

end SelmerRank
