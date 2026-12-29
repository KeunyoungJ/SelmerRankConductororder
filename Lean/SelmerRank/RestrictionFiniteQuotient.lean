import SelmerRank.FiniteTwistedCocycles

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {F E : Type} [Field F] [Field E] [Algebra F E]
    (e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E)

def extensionIntoGeometricField : E →ₐ[F] AlgebraicClosure F :=
  e.symm.toAlgHom.comp (IsScalarTower.toAlgHom F E (AlgebraicClosure E))

theorem restriction_range_iff_fixed (σ : GaloisAut F) :
    σ ∈ (restriction e.toAlgHom).range ↔
      ∀ x : E, σ (extensionIntoGeometricField e x)=extensionIntoGeometricField e x := by
  constructor
  · rintro ⟨τ,rfl⟩ x
    apply e.injective
    change e.toAlgHom (restriction e.toAlgHom τ (e.symm (algebraMap E (AlgebraicClosure E) x))) =
      e (e.symm (algebraMap E (AlgebraicClosure E) x))
    rw [restriction_commutes]
    change τ (e (e.symm (algebraMap E (AlgebraicClosure E) x))) = e (e.symm (algebraMap E (AlgebraicClosure E) x))
    rw [e.apply_symm_apply,τ.commutes]
  · intro h
    let t : AlgebraicClosure E ≃ₐ[F] AlgebraicClosure E := (e.symm.trans σ).trans e
    have ht (x : E) : t (algebraMap E (AlgebraicClosure E) x)=algebraMap E (AlgebraicClosure E) x := by
      change e (σ (extensionIntoGeometricField e x))=_
      rw [h]
      exact e.apply_symm_apply _
    let τ : GaloisAut E := AlgEquiv.ofRingEquiv (f:=t.toRingEquiv) ht
    refine ⟨τ,?_⟩
    ext x
    apply e.injective
    change e.toAlgHom (restriction e.toAlgHom τ x)=_
    rw [restriction_commutes]
    change e (σ (e.symm (e x)))=e (σ x)
    rw [e.symm_apply_apply]

/-- The image of the absolute Galois group of a finite extension has
finite index, proved by its action on the embeddings of that extension. -/
theorem restriction_quotient_finite [FiniteDimensional F E] :
    Finite (GaloisAut F ⧸ (restriction e.toAlgHom).range) := by
  let j := extensionIntoGeometricField e
  let H := (restriction e.toAlgHom).range
  let enc : GaloisAut F ⧸ H → E →ₐ[F] AlgebraicClosure F :=
    Quotient.lift (fun σ => σ.toAlgHom.comp j) (by
      intro σ τ h
      have hf := (restriction_range_iff_fixed e (σ⁻¹*τ)).mp
        (QuotientGroup.leftRel_apply.mp h)
      ext x
      have he := congrArg (fun y => σ y) (hf x)
      change (σ*(σ⁻¹*τ)) (j x)=σ (j x) at he
      rw [show σ*(σ⁻¹*τ)=τ by group] at he
      exact he.symm)
  apply Finite.of_injective enc
  intro q r he
  induction q using Quotient.inductionOn with
  | _ σ =>
    induction r using Quotient.inductionOn with
    | _ τ =>
      apply Quotient.sound
      apply QuotientGroup.leftRel_apply.mpr
      apply (restriction_range_iff_fixed e _).mpr
      intro x
      have h := DFunLike.congr_fun he x
      change σ (j x)=τ (j x) at h
      change σ⁻¹ (τ (j x))=j x
      rw [← h]
      exact σ.symm_apply_apply _

end SelmerRank
