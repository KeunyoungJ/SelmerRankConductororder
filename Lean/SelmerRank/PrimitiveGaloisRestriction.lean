import SelmerRank.FieldRestrictionH1

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable {F E : Type} [Field F] [Field E] [Algebra F E]
    (e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E) (r : E)

def primitiveGeometricRoot : AlgebraicClosure F :=
  e.symm (algebraMap E (AlgebraicClosure E) r)

theorem primitiveRestriction_fixes_root (σ : GaloisAut E) :
    restriction e.toAlgHom σ (primitiveGeometricRoot e r) = primitiveGeometricRoot e r := by
  apply e.injective
  change e.toAlgHom (restriction e.toAlgHom σ (primitiveGeometricRoot e r)) = _
  rw [restriction_commutes]
  simp [primitiveGeometricRoot,σ.commutes]

theorem primitiveRestriction_injective :
    Function.Injective (restriction e.toAlgHom) := by
  intro σ τ he
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  change σ (e.toAlgHom y) = τ (e.toAlgHom y)
  rw [← restriction_commutes,← restriction_commutes,he]

/-- An automorphism of the algebraic closure of the base fixes the
primitive geometric root precisely when it is the restriction of an
automorphism of the algebraic closure over the extension. -/
theorem primitiveRestriction_exists (hr : Algebra.adjoin F ({r}:Set E) = ⊤)
    (τ : GaloisAut F) :
    (∃ σ : GaloisAut E, restriction e.toAlgHom σ = τ) ↔
      τ (primitiveGeometricRoot e r) = primitiveGeometricRoot e r := by
  constructor
  · rintro ⟨σ,rfl⟩
    exact primitiveRestriction_fixes_root e r σ
  · intro hτ
    let t : AlgebraicClosure E ≃ₐ[F] AlgebraicClosure E := (e.symm.trans τ).trans e
    let j : E →ₐ[F] AlgebraicClosure E := IsScalarTower.toAlgHom F E _
    have hroot : t (j r) = j r := by
      change e (τ (e.symm (algebraMap E _ r))) = algebraMap E _ r
      rw [← primitiveGeometricRoot,hτ]
      exact e.apply_symm_apply _
    have hj : t.toAlgHom.comp j = j := by
      apply AlgHom.ext_of_adjoin_eq_top hr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hroot
    let σ : GaloisAut E := AlgEquiv.ofRingEquiv (f:=t.toRingEquiv)
      (fun x => DFunLike.congr_fun hj x)
    refine ⟨σ,?_⟩
    ext x
    apply e.injective
    change e.toAlgHom (restriction e.toAlgHom σ x) = e (τ x)
    rw [restriction_commutes]
    change e (τ (e.symm (e x))) = e (τ x)
    rw [e.symm_apply_apply]

end SelmerRank
