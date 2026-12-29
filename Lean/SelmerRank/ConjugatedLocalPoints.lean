import SelmerRank.ConjugatedLocalEmbedding

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {K L E E' : Type} [Field K] [Field L] [Field E] [Field E']
    [Algebra K L] [Algebra L E] [Algebra L E']
    [Algebra K E] [Algebra K E'] [IsScalarTower K L E] [IsScalarTower K L E']
    (W : WeierstrassCurve K) (σ : L ≃ₐ[K] L) (β : E' ≃+* E)
    (hβ : ∀ x : L, β (algebraMap L E' x) = algebraMap L E (σ x))

local notation "b" => baseLinearClosureTransport σ β hβ

def conjugatedLocalPointMap : ExtensionGeometricPoints (L:=E') W →+
    ExtensionGeometricPoints (L:=E) W :=
  Affine.Point.map (W':=W) (b).toAlgHom

theorem conjugatedLocalPointMap_galois (g : GaloisAut E)
    (P : ExtensionGeometricPoints (L:=E') W) :
    conjugatedLocalPointMap W σ β hβ
      (extensionGaloisMap W (transportedLocalGaloisAut β g) P) =
      extensionGaloisMap W g (conjugatedLocalPointMap W σ β hβ P) := by
  unfold conjugatedLocalPointMap extensionGaloisMap
  rw [Affine.Point.map_map,Affine.Point.map_map]
  have he : (b).toAlgHom.comp ((transportedLocalGaloisAut β g).toAlgHom.restrictScalars K) =
      (g.toAlgHom.restrictScalars K).comp (b).toAlgHom := by
    ext x
    exact transportedLocalGaloisAut_commutes β g x
  rw [he]

theorem conjugatedLocalPointMap_comp (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E')
    (P : GeometricPoints W) :
    conjugatedLocalPointMap W σ β hβ (extensionPointMap W i P) =
      extensionPointMap W ((b).toAlgHom.comp i) P :=
  Affine.Point.map_map i (b).toAlgHom P

end SelmerRank
