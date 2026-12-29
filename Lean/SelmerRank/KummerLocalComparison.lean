import SelmerRank.Selmer

/-! The local condition for any finite level is the vanishing of the
restricted class after forgetting torsion. The same witness works when
changing level. The condition is independent of the chosen embedding. -/

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)
    (i j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) {m : ℕ}

theorem extensionPoint_fixed_descent [CharZero L] (Q : ExtensionGeometricPoints (L:=L) W)
    (h : ∀ σ : GaloisAut L, extensionGaloisMap W σ Q = Q) :
    ∃ P : (W⁄L).toAffine.Point, extensionRationalMap W P = Q := by
  cases Q with
  | zero => exact ⟨0,map_zero _⟩
  | some x y hxy =>
    have hx (σ : GaloisAut L) : σ x = x := (Affine.Point.some.inj (h σ)).1
    have hy (σ : GaloisAut L) : σ y = y := (Affine.Point.some.inj (h σ)).2
    obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx
    obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hy
    have hn : (W⁄L).toAffine.Nonsingular a b := by
      apply (W.toAffine.baseChange_nonsingular
        (Algebra.ofId L (AlgebraicClosure L)).injective a b).mp
      simpa [ha,hb] using hxy
    refine ⟨Affine.Point.some a b hn,?_⟩
    change Affine.Point.some _ _ _ = Affine.Point.some x y hxy
    exact Affine.Point.some.injEq .. |>.mpr ⟨ha,hb⟩

theorem localKummerCondition_iff_coboundary [CharZero L] (c : TorsionCocycle W m) :
    LocalKummerCondition W i c ↔ ∃ Q : ExtensionGeometricPoints (L:=L) W,
      ∀ σ : GaloisAut L, extensionPointMap W i (c.val (restriction i σ)) =
        extensionGaloisMap W σ Q - Q := by
  constructor
  · rintro ⟨Q,_,hQ⟩
    exact ⟨Q,hQ⟩
  · rintro ⟨Q,hQ⟩
    refine ⟨Q,?_,hQ⟩
    obtain ⟨P,hP⟩ := extensionPoint_fixed_descent W (m • Q) (fun σ => by
      rw [map_nsmul,← sub_eq_zero,← nsmul_sub,← hQ,← map_nsmul,c.torsion,map_zero])
    exact ⟨P,hP.symm⟩

theorem embeddings_differ_by_aut :
    ∃ τ : GaloisAut K, ∀ x, i (τ x) = j x := by
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := i.toAlgebra
  let : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  exact ⟨j.restrictNormal' (AlgebraicClosure K),fun x => j.restrictNormal_commutes _ x⟩

theorem restriction_intertwines (τ : GaloisAut K) (hτ : ∀ x, i (τ x) = j x) (σ : GaloisAut L) :
    τ * restriction j σ = restriction i σ * τ := by
  ext x
  apply i.injective
  change i (τ (restriction j σ x)) = i (restriction i σ (τ x))
  rw [hτ,restriction_commutes,restriction_commutes,hτ]

theorem localKummerCondition_change_embedding (c : TorsionCocycle W m)
    (hi : LocalKummerCondition W i c) : LocalKummerCondition W j c := by
  obtain ⟨τ,hτ⟩ := embeddings_differ_by_aut i j
  obtain ⟨Q,⟨P,hP⟩,hQ⟩ := hi
  refine ⟨Q + extensionPointMap W i (c.val τ),⟨P,?_⟩,?_⟩
  · rw [nsmul_add,← map_nsmul,c.torsion,map_zero,add_zero,hP]
  intro σ
  have he : extensionPointMap W j (c.val (restriction j σ)) =
      extensionPointMap W i (galoisPointMap W τ (c.val (restriction j σ))) := by
    unfold extensionPointMap galoisPointMap
    rw [Affine.Point.map_map,show i.comp τ.toAlgHom = j from AlgHom.ext hτ]
  have h := congrArg c.val (restriction_intertwines i j τ hτ σ)
  rw [c.cocycle,c.cocycle] at h
  rw [he,show galoisPointMap W τ (c.val (restriction j σ)) =
    c.val (restriction i σ) + galoisPointMap W (restriction i σ) (c.val τ) - c.val τ
      from eq_sub_of_add_eq (by rw [add_comm]; exact h),
    map_sub,map_add,extensionPointMap_equivariant,hQ,map_add]
  abel

theorem localKummerImage_independent (c : TorsionH1 W m) :
    localKummerImage W i c ↔ localKummerImage W j c := by
  induction c using Quotient.inductionOn with
  | _ a => exact ⟨localKummerCondition_change_embedding W i j a,
      localKummerCondition_change_embedding W j i a⟩

end SelmerRank
