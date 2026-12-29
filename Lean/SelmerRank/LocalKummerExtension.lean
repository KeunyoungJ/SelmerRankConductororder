import SelmerRank.FieldRestrictionH1

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    (W : WeierstrassCurve K)
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure M)

theorem restriction_comp_eq (σ : GaloisAut M) :
    restriction ((j.restrictScalars K).comp i) σ = restriction i (restriction j σ) := by
  ext x
  apply ((j.restrictScalars K).comp i).injective
  change (j.restrictScalars K).comp i (restriction ((j.restrictScalars K).comp i) σ x) =
    j (i (restriction i (restriction j σ) x))
  rw [restriction_commutes]
  change σ (j (i x)) = j (i (restriction i (restriction j σ) x))
  rw [restriction_commutes i,restriction_commutes j]

def localExtensionGeometricMap : ExtensionGeometricPoints (L:=L) W →+
    ExtensionGeometricPoints (L:=M) W :=
  Affine.Point.map (W':=W) (j.restrictScalars K)

theorem localExtensionGeometricMap_comp (P : GeometricPoints W) :
    localExtensionGeometricMap W j (extensionPointMap W i P) =
      extensionPointMap W ((j.restrictScalars K).comp i) P :=
  Affine.Point.map_map i (j.restrictScalars K) P

theorem localExtensionGeometricMap_equivariant (σ : GaloisAut M)
    (Q : ExtensionGeometricPoints (L:=L) W) :
    localExtensionGeometricMap W j (extensionGaloisMap W (restriction j σ) Q) =
      extensionGaloisMap W σ (localExtensionGeometricMap W j Q) := by
  unfold localExtensionGeometricMap extensionGaloisMap
  rw [Affine.Point.map_map,Affine.Point.map_map]
  have he : (j.restrictScalars K).comp ((restriction j σ).toAlgHom.restrictScalars K) =
      (σ.toAlgHom.restrictScalars K).comp (j.restrictScalars K) :=
    AlgHom.ext (restriction_commutes j σ)
  rw [he]

/-- A Kummer condition at one field remains true at every extension of
that field, with the same image of the local geometric witness. -/
theorem localKummerCondition_extend [CharZero L] [CharZero M] {m : ℕ}
    (c : TorsionCocycle W m) (hc : LocalKummerCondition W i c) :
    LocalKummerCondition W ((j.restrictScalars K).comp i) c := by
  rw [localKummerCondition_iff_coboundary] at hc ⊢
  obtain ⟨Q,hQ⟩ := hc
  refine ⟨localExtensionGeometricMap W j Q,fun σ => ?_⟩
  rw [restriction_comp_eq i j,← localExtensionGeometricMap_comp W i j,hQ,map_sub,
    localExtensionGeometricMap_equivariant]

end SelmerRank
