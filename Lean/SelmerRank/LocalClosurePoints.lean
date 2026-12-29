import SelmerRank.FieldRestrictionKummer
import SelmerRank.LocalQuadraticCharacter

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (W : WeierstrassCurve K) (e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E)

/-- Transport geometric points between the two local algebraic closures,
with coefficients still taken from the original global curve. -/
def localClosurePointEquiv : ExtensionGeometricPoints (L:=F) W ≃+
    ExtensionGeometricPoints (L:=E) W where
  toFun := Affine.Point.map (W':=W) (e.toAlgHom.restrictScalars K)
  invFun := Affine.Point.map (W':=W) (e.symm.toAlgHom.restrictScalars K)
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      change Affine.Point.some (e.symm (e x)) (e.symm (e y)) _ = Affine.Point.some x y h
      exact Affine.Point.some.injEq .. |>.mpr ⟨e.symm_apply_apply x,e.symm_apply_apply y⟩
  right_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      change Affine.Point.some (e (e.symm x)) (e (e.symm y)) _ = Affine.Point.some x y h
      exact Affine.Point.some.injEq .. |>.mpr ⟨e.apply_symm_apply x,e.apply_symm_apply y⟩
  map_add' := (Affine.Point.map (W':=W) (e.toAlgHom.restrictScalars K)).map_add

theorem localClosurePointEquiv_comp (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (P : GeometricPoints W) :
    localClosurePointEquiv W e (extensionPointMap W i P) =
      extensionPointMap W ((e.toAlgHom.restrictScalars K).comp i) P :=
  Affine.Point.map_map i (e.toAlgHom.restrictScalars K) P

theorem localClosurePointEquiv_galois (σ : GaloisAut E)
    (Q : ExtensionGeometricPoints (L:=F) W) :
    localClosurePointEquiv W e (extensionGaloisMap W (restriction e.toAlgHom σ) Q) =
      extensionGaloisMap W σ (localClosurePointEquiv W e Q) :=
  localExtensionGeometricMap_equivariant W e.toAlgHom σ Q

end SelmerRank
