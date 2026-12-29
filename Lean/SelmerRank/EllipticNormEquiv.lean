import SelmerRank.EllipticNorm

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    (W : WeierstrassCurve F) (e : L ≃ₐ[F] E)

def extensionPointAlgEquiv : (W⁄L).toAffine.Point ≃+ (W⁄E).toAffine.Point where
  toFun := Affine.Point.map (W':=W) e.toAlgHom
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
  map_add' := (Affine.Point.map (W':=W) e.toAlgHom).map_add

theorem extensionPointAlgEquiv_base (P : W.toAffine.Point) :
    extensionPointAlgEquiv W e (finiteExtensionPointMap (L:=L) W P) =
      finiteExtensionPointMap (L:=E) W P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some (e (algebraMap F L x)) (e (algebraMap F L y)) _ = Affine.Point.some (algebraMap F E x) (algebraMap F E y) _
    exact Affine.Point.some.injEq .. |>.mpr ⟨e.commutes x,e.commutes y⟩

theorem extensionPointAlgEquiv_aut (σ : L ≃ₐ[F] L) (P : (W⁄L).toAffine.Point) :
    extensionPointAlgEquiv W e (finiteExtensionGaloisMap W σ P) =
      finiteExtensionGaloisMap W (e.autCongr σ) (extensionPointAlgEquiv W e P) := by
  unfold extensionPointAlgEquiv finiteExtensionGaloisMap
  change Affine.Point.map (W':=W) e.toAlgHom (Affine.Point.map (W':=W) σ.toAlgHom P) = _
  rw [Affine.Point.map_map]
  change _ = Affine.Point.map (W':=W) (e.autCongr σ).toAlgHom (Affine.Point.map (W':=W) e.toAlgHom P)
  rw [Affine.Point.map_map]
  have he : e.toAlgHom.comp σ.toAlgHom = (e.autCongr σ).toAlgHom.comp e.toAlgHom := by
    ext x
    change e (σ x) = e (σ (e.symm (e x)))
    rw [e.symm_apply_apply]
  rw [he]

variable [FiniteDimensional F L] [IsGalois F L] [FiniteDimensional F E] [IsGalois F E]

omit [IsGalois F L] [IsGalois F E] in
theorem extensionPointAlgEquiv_trace (P : (W⁄L).toAffine.Point) :
    extensionPointAlgEquiv W e (finiteExtensionTrace W P) =
      finiteExtensionTrace W (extensionPointAlgEquiv W e P) := by
  rw [finiteExtensionTrace,AddMonoidHom.finsetSum_apply,map_sum,finiteExtensionTrace,AddMonoidHom.finsetSum_apply]
  apply Fintype.sum_equiv e.autCongr.toEquiv
  intro σ
  exact extensionPointAlgEquiv_aut W e σ P

theorem ellipticNorm_equiv (P : (W⁄L).toAffine.Point) :
    ellipticNorm W (extensionPointAlgEquiv W e P) = ellipticNorm W P := by
  apply finiteExtensionPointMap_injective (L:=E) W
  rw [ellipticNorm_map,← extensionPointAlgEquiv_base W e,ellipticNorm_map,extensionPointAlgEquiv_trace]

include e in
theorem ellipticNorm_range_equiv :
    (ellipticNorm (L:=L) W).range = (ellipticNorm (L:=E) W).range := by
  ext P
  constructor
  · rintro ⟨Q,rfl⟩
    exact ⟨extensionPointAlgEquiv W e Q,ellipticNorm_equiv W e Q⟩
  · rintro ⟨Q,rfl⟩
    obtain ⟨P,rfl⟩ := (extensionPointAlgEquiv W e).surjective Q
    exact ⟨P,(ellipticNorm_equiv W e P).symm⟩

end SelmerRank
