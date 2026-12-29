import SelmerRank.LocalTwistEquiv
import SelmerRank.QuadraticTransferLocal

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
open QuadraticTransfer
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : WeierstrassCurve K)

def extensionEndAction : GaloisAut F →* AddMonoid.End (ExtensionGeometricPoints (L:=F) W) where
  toFun := extensionGaloisMap W
  map_one' := by
    ext P
    cases P <;> rfl
  map_mul' σ τ := by
    ext P
    cases P <;> rfl

theorem extensionEndAction_equivariant (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (σ : GaloisAut F) (P : GeometricPoints W) :
    extensionPointMap W i (galoisEndAction W (restriction i σ) P) =
      extensionEndAction W σ (extensionPointMap W i P) :=
  extensionPointMap_equivariant W i σ P

theorem extensionEndAction_sign_equivariant
    (χ : GaloisAut K →* Multiplicative (ZMod 2))
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) (σ : GaloisAut F) (P : GeometricPoints W) :
    extensionPointMap W i (signTwist χ (galoisEndAction W) (restriction i σ) P) =
      signTwist (χ.comp (restriction i)) (extensionEndAction W) σ (extensionPointMap W i P) := by
  rw [signTwist_apply,signTwist_apply,map_zsmul,extensionEndAction_equivariant]
  rfl

end SelmerRank
