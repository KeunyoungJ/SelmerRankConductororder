import SelmerRank.NormReductionQuotient
import Mathlib.FieldTheory.KummerExtension

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {F L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (W : WeierstrassCurve F)

def finiteExtensionPointMap : W.toAffine.Point →+ (W⁄L).toAffine.Point :=
  Affine.Point.baseChange (W' := W) F L

omit [FiniteDimensional F L] [IsGalois F L] in
theorem finiteExtensionPointMap_injective :
    Function.Injective (finiteExtensionPointMap (L := L) W) :=
  Affine.Point.map_injective _

def finiteExtensionGaloisMap (σ : L ≃ₐ[F] L) : (W⁄L).toAffine.Point →+ (W⁄L).toAffine.Point :=
  Affine.Point.map (W' := W.toAffine) σ.toAlgHom

theorem finiteExtensionPointMap_fixed (P : (W⁄L).toAffine.Point) :
    P ∈ (finiteExtensionPointMap (L := L) W).range ↔
      ∀ σ : L ≃ₐ[F] L, finiteExtensionGaloisMap W σ P = P := by
  constructor
  · rintro ⟨Q,rfl⟩ σ
    exact Affine.Point.map_baseChange (W' := W) σ.toAlgHom Q
  · intro h
    cases P with
    | zero => exact ⟨0,map_zero _⟩
    | some x y hxy =>
      have hx (σ : L ≃ₐ[F] L) : σ x = x := (Affine.Point.some.inj (h σ)).1
      have hy (σ : L ≃ₐ[F] L) : σ y = y := (Affine.Point.some.inj (h σ)).2
      obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) x).mpr hx
      obtain ⟨b,hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) y).mpr hy
      have hn : W.toAffine.Nonsingular a b := by
        apply (W.toAffine.baseChange_nonsingular (Algebra.ofId F L).injective a b).mp
        simpa [ha,hb] using hxy
      exact ⟨Affine.Point.some a b hn,by
        change Affine.Point.some _ _ _ = Affine.Point.some x y hxy
        simp only [Affine.Point.some.injEq]
        exact ⟨ha,hb⟩⟩

def finiteExtensionTrace : (W⁄L).toAffine.Point →+ (W⁄L).toAffine.Point :=
  ∑ σ : L ≃ₐ[F] L, finiteExtensionGaloisMap W σ

theorem finiteExtensionTrace_fixed (P : (W⁄L).toAffine.Point) :
    finiteExtensionTrace W P ∈ (finiteExtensionPointMap W).range := by
  apply (finiteExtensionPointMap_fixed W _).mpr
  intro σ
  rw [finiteExtensionTrace,AddMonoidHom.finsetSum_apply,map_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro τ
  change finiteExtensionGaloisMap W σ (finiteExtensionGaloisMap W τ P) =
    finiteExtensionGaloisMap W (σ*τ) P
  exact Affine.Point.map_map τ.toAlgHom σ.toAlgHom P

def ellipticNorm : (W⁄L).toAffine.Point →+ W.toAffine.Point :=
  ((AddMonoidHom.ofInjective (finiteExtensionPointMap_injective W)).symm.toAddMonoidHom).comp
    (AddMonoidHom.codRestrict (finiteExtensionTrace W) _ (finiteExtensionTrace_fixed W))

theorem ellipticNorm_map (P : (W⁄L).toAffine.Point) :
    finiteExtensionPointMap W (ellipticNorm W P) = finiteExtensionTrace W P := by
  exact congrArg Subtype.val ((AddMonoidHom.ofInjective (finiteExtensionPointMap_injective W)).apply_symm_apply
    ⟨finiteExtensionTrace W P,finiteExtensionTrace_fixed W P⟩)

theorem ellipticNorm_of_base (P : W.toAffine.Point) :
    ellipticNorm W (finiteExtensionPointMap (L := L) W P) = Module.finrank F L • P := by
  apply finiteExtensionPointMap_injective (L := L) W
  rw [ellipticNorm_map,map_nsmul,finiteExtensionTrace,AddMonoidHom.finsetSum_apply]
  simp_rw [fun σ : L ≃ₐ[F] L => (finiteExtensionPointMap_fixed W _).mp ⟨P,rfl⟩ σ]
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

end SelmerRank
