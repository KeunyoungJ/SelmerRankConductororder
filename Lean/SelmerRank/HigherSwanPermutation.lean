import SelmerRank.HigherSwanTorsion

/-! Faithfulness of the action on the nonidentity auxiliary torsion points. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "Ω" => AlgebraicClosure F
local notation "p" => auxiliaryPrime v
local notation "L" => localDivisionField v W
abbrev nonzeroLocalTorsion := {x : (W⁄L).toAffine.Point // p • x = 0 ∧ x ≠ 0}
local notation "U" => nonzeroLocalTorsion v W

theorem local_torsion_action_fixed (σ : L ≃ₐ[LocalField v] L)
    (h : ∀ x : (W⁄L).toAffine.Point, p • x = 0 → Affine.Point.map (W' := W.toAffine) σ.toAlgHom x = x) :
    σ = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext F
  rintro z ⟨x,y,hxy,ht,hz⟩
  let a : L := ⟨x,IntermediateField.subset_adjoin _ _ ⟨x,y,hxy,ht,Or.inl rfl⟩⟩
  let b : L := ⟨y,IntermediateField.subset_adjoin _ _ ⟨x,y,hxy,ht,Or.inr rfl⟩⟩
  have hn : (W⁄L).toAffine.Nonsingular a b := by
    apply ((W⁄L).toAffine.baseChange_nonsingular (Algebra.ofId L Ω).injective a b).mp
    change ((W⁄L).baseChange Ω).toAffine.Nonsingular a.val b.val
    have he : (W⁄L)⁄Ω = W⁄Ω := map_baseChange W (Algebra.ofId L Ω)
    rw [he]
    exact hxy
  have hh : p • (Affine.Point.some a b hn : (W⁄L).toAffine.Point) = 0 := by
    apply Affine.Point.map_injective (W' := W.toAffine) (L).val
    rw [map_nsmul,map_zero]
    exact ht
  have he := h (.some a b hn) hh
  have hv := Affine.Point.some.inj he
  rcases hz with he'|he'
  · subst z
    exact hv.1
  · subst z
    exact hv.2

def localTorsionPermutation : (L ≃ₐ[LocalField v] L) →* Equiv.Perm U where
  toFun σ := Equiv.ofBijective (fun x => ⟨Affine.Point.map (W' := W.toAffine) σ.toAlgHom x.val,
    by rw [←map_nsmul,x.property.1,map_zero],fun he => x.property.2
      (Affine.Point.map_injective (W' := W.toAffine) σ.toAlgHom (he.trans (map_zero _).symm))⟩)
    ⟨fun _ _ he => Subtype.ext (Affine.Point.map_injective (W' := W.toAffine) σ.toAlgHom
      (congrArg Subtype.val he)),fun x => by
      let g := Affine.Point.map (W' := W.toAffine) σ.symm.toAlgHom
      refine ⟨⟨g x.val,by rw [←map_nsmul,x.property.1,map_zero],fun he => x.property.2
        (Affine.Point.map_injective (W' := W.toAffine) σ.symm.toAlgHom (he.trans (map_zero _).symm))⟩,?_⟩
      apply Subtype.ext
      change Affine.Point.map (W' := W.toAffine) σ.toAlgHom (Affine.Point.map (W' := W.toAffine)
        σ.symm.toAlgHom x.val) = x.val
      rw [Affine.Point.map_map]
      cases x.val with
      | zero => rfl
      | some a b h => exact Affine.Point.some.injEq .. |>.mpr ⟨σ.apply_symm_apply _,σ.apply_symm_apply _⟩⟩
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change Affine.Point.map (W' := W.toAffine) (Algebra.ofId L L) x.val = x.val
    exact Affine.Point.map_id _
  map_mul' σ τ := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change Affine.Point.map (W' := W.toAffine) (σ.toAlgHom.comp τ.toAlgHom) x.val =
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom (Affine.Point.map (W' := W.toAffine) τ.toAlgHom x.val)
    exact (Affine.Point.map_map _ _ _).symm


theorem local_torsion_perm_faithful (σ : L ≃ₐ[LocalField v] L)
    (h : localTorsionPermutation v W σ = 1) : σ = 1 := by
  apply local_torsion_action_fixed v W
  intro x hx
  by_cases he : x = 0
  · rw [he,map_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun h ⟨x,hx,he⟩)

theorem local_nonzero_torsion_card (hW : W.Δ ≠ 0) :
    Nat.card U = p^2 - 1 := by
  let T := {x : (W⁄L).toAffine.Point // p • x = 0}
  let z : T := ⟨0,by simp⟩
  let : Finite T := Nat.finite_of_card_ne_zero (by
    rw [local_division_torsion_card v W hW]
    exact pow_ne_zero _ (auxiliaryPrime_spec v).1.ne_zero)
  let : Fintype T := Fintype.ofFinite _
  let e : U ≃ {x : T // x ≠ z} :=
    ⟨fun x => ⟨⟨x.val,x.property.1⟩,fun h => x.property.2 (congrArg Subtype.val h)⟩,
      fun x => ⟨x.val.val,x.val.property,fun h => x.property (Subtype.ext h)⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x => x = z),
    Fintype.card_subtype_eq,←Nat.card_eq_fintype_card,local_division_torsion_card v W hW]

theorem local_torsion_two_order (hW : W.Δ ≠ 0) (hv : residueCharacteristic v ≠ 2)
    (σ : L ≃ₐ[LocalField v] L) : σ^6 = 1 := by
  have hc := local_nonzero_torsion_card v W hW
  rw [auxiliaryPrime,ite_eq_right hv] at hc
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have hp : Nat.card (Equiv.Perm U) = 6 := by rw [Nat.card_perm,hc]; decide
  apply local_torsion_perm_faithful v W
  rw [map_pow,←hp]
  exact pow_card_eq_one'

theorem local_torsion_tame_order (hW : W.Δ ≠ 0) (hv : 5 ≤ residueCharacteristic v)
    (σ : L ≃ₐ[LocalField v] L) : σ^6 = 1 :=
  local_torsion_two_order v W hW (by omega) σ

end SelmerRank.HigherRecord

