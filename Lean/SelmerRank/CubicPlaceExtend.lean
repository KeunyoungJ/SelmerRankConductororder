import SelmerRank.CubicSplit
import SelmerRank.CompletionExtensionMap
import SelmerRank.LocalKummerExtension

/-! Transporting a split cubic projective cocycle to a place above a finite place. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option Elab.async false
noncomputable section
open Matrix NumberField
open scoped Classical NumberField NumberField.LiesOver MatrixGroups

namespace SelmerRank.CubicPlaceExtend
open CubicRational (gal)
open CubicDescent (SplitAt LocallySplit)

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => PGL(Fin 3,Ω)

theorem map_comp {F M N : Type} [Field F] [Field M] [Field N]
    (φ : F →+* M) (ψ : M →+* N) (g : PGL(Fin 3,F)) :
    ProjGenLinGroup.map ψ (ProjGenLinGroup.map φ g) = ProjGenLinGroup.map (ψ.comp φ) g := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk]
  rfl

theorem map_gal {F M : Type} [Field F] [Field M] [Algebra F M]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure M) (σ : GaloisAut M)
    (g : PGL(Fin 3,AlgebraicClosure F)) :
    gal σ (ProjGenLinGroup.map i.toRingHom g) =
      ProjGenLinGroup.map i.toRingHom (gal (restriction i σ) g) := by
  have he : σ.toRingHom.comp i.toRingHom =
      i.toRingHom.comp (restriction i σ).toRingHom :=
    RingHom.ext fun x => (restriction_commutes i σ x).symm
  rw [gal,gal,map_comp,map_comp,he]

theorem extend {L M : Type} [Field L] [Field M] [Algebra K L] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M]
    (i : Ω →ₐ[K] AlgebraicClosure L) (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure M)
    (a : GaloisAut K → G) (hi : SplitAt i a) :
    SplitAt ((j.restrictScalars K).comp i) a := by
  obtain ⟨g,hg⟩ := hi
  refine ⟨ProjGenLinGroup.map j.toRingHom g,fun σ => ?_⟩
  rw [restriction_comp_eq,map_gal,← map_inv,← map_mul,hg,map_comp]
  rfl

theorem change_embedding {M : Type} [Field M] [Algebra K M]
    (i j : Ω →ₐ[K] AlgebraicClosure M)
    (a : GaloisAut K → G) (hc : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ)) (hi : SplitAt i a) :
    SplitAt j a := by
  obtain ⟨τ,hτ⟩ := embeddings_differ_by_aut i j
  obtain ⟨g,hg⟩ := hi
  refine ⟨g * ProjGenLinGroup.map i.toRingHom (a τ), fun σ => ?_⟩
  have h := congrArg a (restriction_intertwines i j τ hτ σ)
  rw [hc,hc] at h
  have he : i.toRingHom.comp τ.toRingHom = j.toRingHom := RingHom.ext hτ
  rw [map_mul,map_gal,_root_.mul_inv_rev,mul_assoc,← mul_assoc g⁻¹,hg,← map_mul,← h,
    map_mul,inv_mul_cancel_left,gal,map_comp,he]

variable [NumberField K] (E : IntermediateField K (AlgebraicClosure K)) [NumberField E] (w : FinitePrime E)

/-- A prescribed embedding may induce a different place on E than the chosen
extension of the base embedding. Its restriction is conjugate to the one
obtained by extending the base embedding. -/
theorem restricted_conjugate (i : Ω →ₐ[K] AlgebraicClosure (LocalField w)) :
    ∃ τ : GaloisAut K, ∃ ρ : GaloisAut (LocalField w) →* GaloisAut (LocalField (underPrime K w)),
      ∀ η, τ * restriction i η = restriction (finitePlaceEmbedding (underPrime K w)) (ρ η) * τ := by
  let v := underPrime K w
  let : Algebra (LocalField v) (LocalField w) := finiteCompletionAlgebra v w
  let : IsScalarTower K (LocalField v) (LocalField w) := finiteCompletionTower v w
  let j : AlgebraicClosure (LocalField v) →ₐ[LocalField v] AlgebraicClosure (LocalField w) :=
    IsAlgClosed.lift
  let e := (j.restrictScalars K).comp (finitePlaceEmbedding v)
  obtain ⟨τ,hτ⟩ := embeddings_differ_by_aut e i
  refine ⟨τ,restriction j,fun η => ?_⟩
  rw [restriction_intertwines e i τ hτ η]
  exact congrArg (· * τ) (restriction_comp_eq (finitePlaceEmbedding v) j η)

theorem split_for_all (a : GaloisAut K → G)
    (hc : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ)) (hl : LocallySplit a)
    (i : Ω →ₐ[K] AlgebraicClosure (LocalField w)) : SplitAt i a := by
  let v := underPrime K w
  let : Algebra (LocalField v) (LocalField w) := finiteCompletionAlgebra v w
  let : IsScalarTower K (LocalField v) (LocalField w) := finiteCompletionTower v w
  let j : AlgebraicClosure (LocalField v) →ₐ[LocalField v] AlgebraicClosure (LocalField w) :=
    IsAlgClosed.lift
  exact change_embedding _ i a hc (extend (finitePlaceEmbedding v) j a (hl.1 v))

/-- Extend the embedding of E into its actual completion, then use the
cocycle identity to change the chosen embedding of the base closure. -/
theorem split_at (a : GaloisAut K → G)
    (hc : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ)) (hl : LocallySplit a) :
    ∃ i : Ω →ₐ[K] AlgebraicClosure (LocalField w),
      (∀ x : E, i x.val = algebraMap E (AlgebraicClosure (LocalField w)) x) ∧ SplitAt i a := by
  let i : Ω →ₐ[E] AlgebraicClosure (LocalField w) := IsAlgClosed.lift
  exact ⟨i.restrictScalars K,fun x => i.commutes x,split_for_all E w a hc hl _⟩


omit [NumberField K] in
theorem restriction_fixed (i : Ω →ₐ[K] AlgebraicClosure (LocalField w))
    (hi : ∀ x : E, i x.val = algebraMap E (AlgebraicClosure (LocalField w)) x)
    (τ : GaloisAut (LocalField w)) (x : E) :
    restriction i τ x.val = x.val := by
  apply i.injective
  change i (restriction i τ x.val) = i x.val
  rw [restriction_commutes,hi,IsScalarTower.algebraMap_apply E (LocalField w) _,τ.commutes]

end SelmerRank.CubicPlaceExtend
