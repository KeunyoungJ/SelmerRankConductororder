import SelmerRank.LocalKummerExtension

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] (W : WeierstrassCurve K)
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure M)

def nestedGeometricEquiv : ExtensionGeometricPoints (L:=M) W ≃+
    ExtensionGeometricPoints (L:=M) (W⁄L) :=
  Affine.Point.equivOfEq (map_baseChange W (Algebra.ofId L (AlgebraicClosure M))).symm

theorem nestedGeometricEquiv_restriction (P : GeometricPoints W) :
    extensionPointMap (W⁄L) j (restrictionPointMap W i P) =
      nestedGeometricEquiv (L:=L) (M:=M) W (extensionPointMap W ((j.restrictScalars K).comp i) P) := by
  cases P with
  | zero =>
    change extensionPointMap (W⁄L) j (restrictionPointMap W i 0) =
      nestedGeometricEquiv (L:=L) (M:=M) W (extensionPointMap W ((j.restrictScalars K).comp i) 0)
    simp only [map_zero]
  | some x y h =>
    unfold restrictionPointMap extensionPointBaseChangeEquiv nestedGeometricEquiv extensionPointMap
    simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,Affine.Point.map_some]
    erw [Affine.Point.equivOfEq_some,Affine.Point.equivOfEq_some,Affine.Point.map_some]
    rfl

theorem nestedGeometricEquiv_galois (σ : GaloisAut M) (P : ExtensionGeometricPoints (L:=M) W) :
    nestedGeometricEquiv (L:=L) (M:=M) W (extensionGaloisMap W σ P) =
      extensionGaloisMap (W⁄L) σ (nestedGeometricEquiv (L:=L) (M:=M) W P) := by
  cases P with
  | zero =>
    change nestedGeometricEquiv (L:=L) (M:=M) W (extensionGaloisMap W σ 0) =
      extensionGaloisMap (W⁄L) σ (nestedGeometricEquiv (L:=L) (M:=M) W 0)
    simp only [map_zero]
  | some x y h =>
    unfold nestedGeometricEquiv extensionGaloisMap
    simp only [Affine.Point.map_some]
    erw [Affine.Point.equivOfEq_some,Affine.Point.equivOfEq_some,Affine.Point.map_some]
    rfl

/-- The Kummer condition tested after restricting a global cocycle is
the condition for the composite embedding of algebraic closures. -/
theorem fieldRestrictCocycle_localKummer_iff [CharZero M] {m : ℕ} (c : TorsionCocycle W m) :
    LocalKummerCondition (W⁄L) j (fieldRestrictCocycle W i m c) ↔
      LocalKummerCondition W ((j.restrictScalars K).comp i) c := by
  rw [localKummerCondition_iff_coboundary,localKummerCondition_iff_coboundary]
  let e := nestedGeometricEquiv (L:=L) (M:=M) W
  constructor
  · rintro ⟨Q,hQ⟩
    refine ⟨e.symm Q,fun σ => ?_⟩
    apply e.injective
    rw [map_sub,nestedGeometricEquiv_galois,AddEquiv.apply_symm_apply]
    rw [restriction_comp_eq i j,← nestedGeometricEquiv_restriction]
    exact hQ σ
  · rintro ⟨Q,hQ⟩
    refine ⟨e Q,fun σ => ?_⟩
    change extensionPointMap (W⁄L) j (restrictionPointMap W i (c.val (restriction i (restriction j σ)))) = _
    rw [nestedGeometricEquiv_restriction,← restriction_comp_eq i j,hQ,map_sub,nestedGeometricEquiv_galois]

end SelmerRank
