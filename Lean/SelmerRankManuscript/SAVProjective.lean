import SelmerRankManuscript.SAVBridge
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

/-! A comparison of the projective point functor with scheme points suffices
for the global and all completion maps used in the Sha transfer. -/
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] (W : WeierstrassCurve K)

def projectiveClassMap {F G : Type} [Field F] [Field G] (f : F →+* G) :
    Projective.PointClass F → Projective.PointClass G :=
  Quotient.map (fun p => f ∘ p) (fun p q h => by
    obtain ⟨u, rfl⟩ := h
    refine ⟨Units.map f.toMonoidHom u, ?_⟩
    ext i
    exact (map_mul f u.val (q i)).symm)

def projectiveGeometricPoints :
    GeometricPoints W ≃+ (W⁄(AlgebraicClosure K)).toProjective.Point :=
  (Projective.Point.toAffineAddEquiv _).symm

theorem projective_geometric_galois (σ : GaloisAut K) (P : GeometricPoints W) :
    (projectiveGeometricPoints W (galoisPointMap W σ P)).point =
      projectiveClassMap σ.toRingHom (projectiveGeometricPoints W P).point := by
  cases P with
  | zero =>
    change (⟦![0, 1, 0]⟧ : Projective.PointClass _) = ⟦σ ∘ ![0, 1, 0]⟧
    rw [Projective.comp_fin3, map_zero, map_one]
  | some x y h =>
    change (⟦![σ x, σ y, 1]⟧ : Projective.PointClass _) = ⟦σ ∘ ![x, y, 1]⟧
    rw [Projective.comp_fin3, map_one]

theorem projective_geometric_restriction {L : Type} [Field L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (P : GeometricPoints W) :
    (projectiveGeometricPoints (W⁄L) (restrictionPointMap W i P)).point =
      projectiveClassMap i.toRingHom (projectiveGeometricPoints W P).point := by
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, map_zero]
    change (⟦![0, 1, 0]⟧ : Projective.PointClass _) = ⟦i ∘ ![0, 1, 0]⟧
    rw [Projective.comp_fin3, map_zero, map_one]
  | some x y h =>
    unfold restrictionPointMap extensionPointBaseChangeEquiv
    rw [AddMonoidHom.comp_apply]
    change (projectiveGeometricPoints (W⁄L)
      (Affine.Point.equivOfEq (map_baseChange W (Algebra.ofId L (AlgebraicClosure L))).symm
        (Affine.Point.some (i x) (i y) _))).point = _
    erw [Affine.Point.equivOfEq_some]
    change (⟦![i x, i y, 1]⟧ : Projective.PointClass _) = ⟦i ∘ ![x, y, 1]⟧
    rw [Projective.comp_fin3, map_one]

variable [NumberField K] (A : SAV.AbVar K)

/-- An actual scheme-point realization must commute with maps of the
coordinate fields. The condition is stated using homogeneous classes. -/
theorem sav_sha_finite_of_projective_points
    (E : ∀ (F : Type) [Field F] [Algebra K F] [IsAlgClosed F],
      A.Point F ≃+ (W⁄F).toProjective.Point)
    (hE : ∀ (F G : Type) [Field F] [Field G] [Algebra K F] [Algebra K G]
      [IsAlgClosed F] [IsAlgClosed G]
      (f : F →ₐ[K] G) (P : A.Point F),
        (E G (A.map f P)).point = projectiveClassMap f.toRingHom (E F P).point)
    (hfin : SAV.Theorem1_2) : Finite (PointSha W) := by
  let e := (projectiveGeometricPoints W).trans (E (AlgebraicClosure K)).symm
  have he : ∀ g x, e (galoisPointMap W g x) = A.act g (e x) := by
    intro g x
    apply (E (AlgebraicClosure K)).injective
    apply Projective.Point.ext
    change (E _ ((E _).symm (projectiveGeometricPoints W (galoisPointMap W g x)))).point =
      (E _ (A.map (SAV.galHom K g) ((E _).symm (projectiveGeometricPoints W x)))).point
    rw [hE, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact projective_geometric_galois W g x
  have hbase (v : SAV.Place K) :
      (W⁄v.Completion)⁄(AlgebraicClosure v.Completion) = W⁄(AlgebraicClosure v.Completion) :=
    map_baseChange W (Algebra.ofId v.Completion (AlgebraicClosure v.Completion))
  let q (v : SAV.Place K) : GeometricPoints (W⁄v.Completion) →+
      A.Point (AlgebraicClosure v.Completion) :=
    ((Affine.Point.equivOfEq (hbase v)).trans
      ((Projective.Point.toAffineAddEquiv _).symm.trans
        (E (AlgebraicClosure v.Completion)).symm)).toAddMonoidHom
  have hq (v : SAV.Place K) (x : GeometricPoints (W⁄v.Completion)) :
      (E _ (q v x)).point = (projectiveGeometricPoints (W⁄v.Completion) x).point := by
    change (E _ ((E _).symm (Projective.Point.fromAffine
      (Affine.Point.equivOfEq (hbase v) x)))).point = _
    rw [AddEquiv.apply_symm_apply]
    cases x with
    | zero => rfl
    | some x y h => rw [Affine.Point.equivOfEq_some]; rfl
  apply sav_sha_finite_of_points A W e he q _ _ hfin
  · intro v g x
    apply (E (AlgebraicClosure v.Completion)).injective
    apply Projective.Point.ext
    change _ = (E _ (A.map (SAV.galHom K g) (q v x))).point
    rw [hE, hq, hq]
    exact projective_geometric_galois (W⁄v.Completion) g x
  · intro v x
    apply (E (AlgebraicClosure v.Completion)).injective
    apply Projective.Point.ext
    rw [hE, hq]
    change _ = projectiveClassMap _ (E _ ((E _).symm (projectiveGeometricPoints W x))).point
    rw [AddEquiv.apply_symm_apply]
    exact projective_geometric_restriction W (savEmbedding v) x

end SelmerRank.HigherRecord
