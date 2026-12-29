import SelmerRank.CoherentLocalEmbedding
import SelmerRank.QuadraticTransferLocal

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
open QuadraticTransfer

variable {K L F E : Type} [Field K] [Field L] [Field F] [Field E]
    [Algebra K L] [Algebra K F] [Algebra F E] [Algebra L E]
    [Algebra K E] [IsScalarTower K F E] [IsScalarTower K L E]
    (W : WeierstrassCurve K) (a : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L)
    (e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure E)
    (χ : GaloisAut K →* Multiplicative (ZMod 2)) (eG : GaloisAut L ≃* χ.ker)
    (heG : ∀ σ, (eG σ).val = restriction a.toAlgHom σ)

local notation "i" => coherentLocalEmbedding a e j
local notation "ρ" => restriction i
local notation "eP" => extensionGeometricEquiv W a

include heG in
/-- A local Kummer witness over the extension descends to a coboundary
on the local character kernel through compatible closure embeddings. -/
theorem coherentPullback_localCoboundary [CharZero E]
    (hker : ∀ g : (χ.comp ρ).ker, ∃ σ : GaloisAut E, restriction e.toAlgHom σ = g.val)
    {m : ℕ} (c : TorsionCocycle (W⁄L) m) (hc : LocalKummerCondition (W⁄L) j c) :
    ∃ Q : ExtensionGeometricPoints (L:=F) W,
      ∀ g : (χ.comp ρ).ker,
        extensionPointMap W i
          ((eP).symm (c.val (eG.symm (localKernelMap χ ρ g)))) =
          extensionGaloisMap W g Q-Q := by
  let H := (localClosurePointEquiv W e).trans (nestedGeometricEquiv (L:=L) (M:=E) W)
  obtain ⟨Q,hQ⟩ := (localKummerCondition_iff_coboundary (W⁄L) j c).mp hc
  refine ⟨H.symm Q,fun g => ?_⟩
  obtain ⟨σ,hσ⟩ := hker g
  have hg : eG.symm (localKernelMap χ ρ g) = restriction j σ := by
    apply eG.injective
    rw [eG.apply_symm_apply]
    apply Subtype.ext
    change restriction i g.val = (eG (restriction j σ)).val
    rw [← hσ,heG]
    exact coherentLocalRestriction a e j σ
  have hmap (P : GeometricPoints W) : H (extensionPointMap W i P) =
      extensionPointMap (W⁄L) j (eP P) := by
    change nestedGeometricEquiv (L:=L) (M:=E) W
      (localClosurePointEquiv W e (extensionPointMap W i P)) = _
    rw [localClosurePointEquiv_comp,coherentLocalEmbedding_comp,← nestedGeometricEquiv_restriction]
    rfl
  have hact (P : ExtensionGeometricPoints (L:=F) W) :
      H (extensionGaloisMap W g P) = extensionGaloisMap (W⁄L) σ (H P) := by
    change nestedGeometricEquiv (L:=L) (M:=E) W
      (localClosurePointEquiv W e (extensionGaloisMap W g P)) = _
    rw [← hσ,localClosurePointEquiv_galois,nestedGeometricEquiv_galois]
    rfl
  apply H.injective
  rw [hmap,hg,AddEquiv.apply_symm_apply,map_sub,hact,AddEquiv.apply_symm_apply]
  exact hQ σ

end SelmerRank
