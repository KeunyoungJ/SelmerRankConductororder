import SelmerRank.QuadraticGaloisSubgroup
import SelmerRank.H1GroupEquiv

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

section Extension

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)
variable (e : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L)

def extensionPointEquivOfAlgEquiv : GeometricPoints W ≃+ ExtensionGeometricPoints (L:=L) W where
  toFun := extensionPointMap W e.toAlgHom
  invFun := Affine.Point.map (W':=W) e.symm.toAlgHom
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
  map_add' := (extensionPointMap W e.toAlgHom).map_add

def extensionPointBaseChangeEquiv :
    ExtensionGeometricPoints (L:=L) W ≃+ GeometricPoints (W⁄L) :=
  Affine.Point.equivOfEq (map_baseChange W (Algebra.ofId L (AlgebraicClosure L))).symm

theorem extensionPointBaseChangeEquiv_galois (σ : GaloisAut L)
    (Q : ExtensionGeometricPoints (L:=L) W) :
    extensionPointBaseChangeEquiv W (extensionGaloisMap W σ Q) =
      galoisPointMap (W⁄L) σ (extensionPointBaseChangeEquiv W Q) := by
  cases Q with
  | zero => rfl
  | some x y h =>
    unfold extensionPointBaseChangeEquiv
    change (Affine.Point.equivOfEq _) (.some (σ x) (σ y) _) =
      galoisPointMap _ σ ((Affine.Point.equivOfEq _) (.some x y h))
    erw [Affine.Point.equivOfEq_some]

def extensionGeometricEquiv : GeometricPoints W ≃+ GeometricPoints (W⁄L) :=
  (extensionPointEquivOfAlgEquiv W e).trans (extensionPointBaseChangeEquiv W)

theorem extensionGeometricEquiv_galois (σ : GaloisAut L) (P : GeometricPoints W) :
    extensionGeometricEquiv W e (galoisPointMap W (restriction e.toAlgHom σ) P) =
      galoisPointMap (W⁄L) σ (extensionGeometricEquiv W e P) := by
  change extensionPointBaseChangeEquiv W
      (extensionPointMap W e.toAlgHom (galoisPointMap W (restriction e.toAlgHom σ) P)) = _
  rw [extensionPointMap_equivariant,extensionPointBaseChangeEquiv_galois]
  rfl

end Extension

end SelmerRank
