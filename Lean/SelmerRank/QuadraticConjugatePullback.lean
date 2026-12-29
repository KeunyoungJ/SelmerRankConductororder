import SelmerRank.QuadraticLocalPullback
import SelmerRank.ConjugatedLocalPoints

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
open QuadraticTransfer

def conjugateKernelElement {G : Type} [Group G] (χ : G →* Multiplicative (ZMod 2))
    (τ : G) (g : χ.ker) : χ.ker :=
  ⟨τ⁻¹*g.val*τ,by
    change χ (τ⁻¹*g.val*τ)=1
    have hg : χ g.val=1 := g.property
    rw [map_mul,map_mul,map_inv,hg,mul_one,inv_mul_cancel]⟩

variable {K L F E E' : Type} [Field K] [Field L] [Field F] [Field E] [Field E']
    [Algebra K L] [Algebra K F] [Algebra F E] [Algebra L E] [Algebra K E]
    [IsScalarTower K F E] [IsScalarTower K L E]
    [Algebra L E'] [Algebra K E'] [IsScalarTower K L E']
    (W : WeierstrassCurve K) (a : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L)
    (e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure E)
    (χ : GaloisAut K →* Multiplicative (ZMod 2)) (eG : GaloisAut L ≃* χ.ker)
    (heG : ∀ σ, (eG σ).val = restriction a.toAlgHom σ)
    (τ : GaloisAut K) (σ : L ≃ₐ[K] L) (α : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L)
    (hα : ∀ x : L, α (algebraMap L (AlgebraicClosure L) x) = algebraMap L _ (σ x))
    (hαa : ∀ x, α (a x) = a (τ x))
    (β : E' ≃+* E) (hβ : ∀ x : L, β (algebraMap L E' x) = algebraMap L E (σ x))

local notation "i" => coherentLocalEmbedding a e j
local notation "ρ" => restriction i
local notation "eP" => extensionGeometricEquiv W a
local notation "j'" => conjugatedLocalEmbedding σ α hα β hβ j

include heG hαa in
/-- The local witness at the conjugated place gives the second
coboundary needed in the split quadratic transfer formula. -/
theorem coherentConjugatePullback_localCoboundary [CharZero E']
    (hker : ∀ g : (χ.comp ρ).ker, ∃ u : GaloisAut E, restriction e.toAlgHom u = g.val)
    {m : ℕ} (c : TorsionCocycle (W⁄L) m) (hc : LocalKummerCondition (W⁄L) j' c) :
    ∃ Q : ExtensionGeometricPoints (L:=F) W,
      ∀ g : (χ.comp ρ).ker, extensionPointMap W i
        (galoisPointMap W τ ((eP).symm
          (c.val (eG.symm (conjugateKernelElement χ τ (localKernelMap χ ρ g)))))) =
          extensionGaloisMap W g Q-Q := by
  let H := localClosurePointEquiv W e
  let B := conjugatedLocalPointMap W σ β hβ
  let T := nestedGeometricEquiv (L:=L) (M:=E') W
  obtain ⟨Q,hQ⟩ := (localKummerCondition_iff_coboundary (W⁄L) j' c).mp hc
  refine ⟨H.symm (B (T.symm Q)),fun g => ?_⟩
  obtain ⟨u,hu⟩ := hker g
  let u' := transportedLocalGaloisAut β u
  have hg : eG.symm (conjugateKernelElement χ τ (localKernelMap χ ρ g)) = restriction j' u' := by
    apply eG.injective
    rw [eG.apply_symm_apply]
    apply Subtype.ext
    change τ⁻¹*ρ g.val*τ = (eG (restriction j' u')).val
    rw [heG]
    ext x
    apply τ.injective
    apply a.injective
    change a (τ (τ.symm (ρ g.val (τ x)))) = a (τ (restriction a.toAlgHom (restriction j' u') x))
    rw [τ.apply_symm_apply]
    symm
    calc
      a (τ (restriction a.toAlgHom (restriction j' u') x)) =
          α (a (restriction a.toAlgHom (restriction j' u') x)) := (hαa _).symm
      _ = α (restriction j' u' (a x)) := congrArg α (restriction_commutes a.toAlgHom (restriction j' u') x)
      _ = restriction j u (α (a x)) := conjugatedLocalRestriction σ α hα β hβ j u (a x)
      _ = restriction j u (a (τ x)) := by rw [hαa]
      _ = a (ρ g.val (τ x)) := by
        have hh := restriction_commutes a.toAlgHom (restriction j u) (τ x)
        have heq := coherentLocalRestriction a e j u
        rw [hu] at heq
        rw [← heq] at hh
        exact hh.symm
  have htransport (P : GeometricPoints W) :
      H (extensionPointMap W i (galoisPointMap W τ P)) =
        B (extensionPointMap W (((j').restrictScalars K).comp a.toAlgHom) P) := by
    change localClosurePointEquiv W e (extensionPointMap W i (galoisPointMap W τ P)) =
      conjugatedLocalPointMap W σ β hβ (extensionPointMap W (((j').restrictScalars K).comp a.toAlgHom) P)
    rw [localClosurePointEquiv_comp,coherentLocalEmbedding_comp,conjugatedLocalPointMap_comp]
    unfold extensionPointMap galoisPointMap
    rw [Affine.Point.map_map]
    have he : ((j.restrictScalars K).comp a.toAlgHom).comp τ.toAlgHom =
        (baseLinearClosureTransport σ β hβ).toAlgHom.comp (((j').restrictScalars K).comp a.toAlgHom) := by
      ext x
      change j (a (τ x)) = (baseLinearClosureTransport σ β hβ) (j' (a x))
      rw [← hαa]
      exact (conjugatedLocalEmbedding_comp σ α hα β hβ j (a x)).symm
    rw [he]
  have hlocal : extensionPointMap W (((j').restrictScalars K).comp a.toAlgHom)
      ((eP).symm (c.val (restriction j' u'))) =
      extensionGaloisMap W u' (T.symm Q)-T.symm Q := by
    apply T.injective
    change nestedGeometricEquiv (L:=L) (M:=E') W
      (extensionPointMap W (((j').restrictScalars K).comp a.toAlgHom)
        ((eP).symm (c.val (restriction j' u')))) = _
    rw [← nestedGeometricEquiv_restriction]
    change extensionPointMap (W⁄L) j' (eP ((eP).symm (c.val (restriction j' u')))) = _
    rw [AddEquiv.apply_symm_apply,map_sub,nestedGeometricEquiv_galois]
    change extensionPointMap (W⁄L) j' (c.val (restriction j' u')) =
      extensionGaloisMap (W⁄L) u' (T (T.symm Q))-T (T.symm Q)
    rw [AddEquiv.apply_symm_apply]
    exact hQ u'
  apply H.injective
  rw [htransport,hg,hlocal,map_sub,conjugatedLocalPointMap_galois]
  change extensionGaloisMap W u (B (T.symm Q))-B (T.symm Q) = _
  rw [map_sub,← hu]
  change _ = localClosurePointEquiv W e (extensionGaloisMap W (restriction e.toAlgHom u)
    (H.symm (B (T.symm Q)))) - _
  rw [localClosurePointEquiv_galois]
  change _ = extensionGaloisMap W u (H (H.symm _))-H (H.symm _)
  rw [AddEquiv.apply_symm_apply]

end SelmerRank
