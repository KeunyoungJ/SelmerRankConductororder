import SelmerRank.HigherSwanCompare
import SelmerRank.ConductorInvariance
import SelmerRank.GaloisPoints

/-! Equivariant auxiliary torsion bijections determine the division field
and all lower ramification fixed-point counts. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "Ω" => AlgebraicClosure F
local notation "p" => auxiliaryPrime v
variable (W V : WeierstrassCurve (LocalField v))
abbrev localGeometricTorsion := {x : GeometricPoints W // p • x = 0}

def localGeometricAction (σ : GaloisAut F) (P : localGeometricTorsion v W) : localGeometricTorsion v W :=
  ⟨galoisPointMap W σ P.val, by rw [←map_nsmul,P.property,map_zero]⟩

def LocalTorsionEquivariant : Prop :=
  ∃ e : localGeometricTorsion v W ≃ localGeometricTorsion v V, ∀ σ : GaloisAut F, ∀ P : localGeometricTorsion v W,
    e (localGeometricAction v W σ P) = localGeometricAction v V σ (e P)

theorem local_torsion_field_iff (σ : GaloisAut F) :
    σ ∈ (localDivisionField v W).fixingSubgroup ↔
      ∀ P : localGeometricTorsion v W, localGeometricAction v W σ P = P := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro h ⟨P,hP⟩
    apply Subtype.ext
    cases P with
    | zero => exact map_zero _
    | some x y hxy =>
      have hx := h x (IntermediateField.subset_adjoin _ _ ⟨x,y,hxy,hP,Or.inl rfl⟩)
      have hy := h y (IntermediateField.subset_adjoin _ _ ⟨x,y,hxy,hP,Or.inr rfl⟩)
      change Affine.Point.some (σ x) (σ y) _ = .some x y hxy
      exact Affine.Point.some.injEq .. |>.mpr ⟨hx,hy⟩
  · intro h x hx
    apply IntermediateField.adjoin_induction F (s:=localTorsionCoordinates v W)
      (motive:=fun z _ => σ z = z) ?_ ?_ ?_ ?_ ?_ hx
    · rintro z ⟨a,b,hab,ht,hz⟩
      have he := Affine.Point.some.inj (congrArg Subtype.val (h ⟨.some a b hab,ht⟩))
      exact hz.elim (fun h' => h'.symm ▸ he.1) (fun h' => h'.symm ▸ he.2)
    · exact σ.commutes
    · intro a b _ _ ha hb
      rw [map_add,ha,hb]
    · intro a _ ha
      rw [map_inv₀,ha]
    · intro a b _ _ ha hb
      rw [map_mul,ha,hb]

theorem local_torsion_field_eq (h : LocalTorsionEquivariant v W V) :
    localDivisionField v W = localDivisionField v V := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨e,he⟩ := h
  rw [← InfiniteGalois.fixedField_fixingSubgroup (localDivisionField v W),
    ← InfiniteGalois.fixedField_fixingSubgroup (localDivisionField v V)]
  apply congrArg (fun G : Subgroup (GaloisAut F) => IntermediateField.fixedField G)
  ext σ
  rw [local_torsion_field_iff,local_torsion_field_iff]
  constructor
  · intro h Q
    obtain ⟨P,rfl⟩ := e.surjective Q
    rw [←he,h]
  · intro h P
    exact e.injective ((he σ P).trans (h _))

def localGeometricFixed (L : IntermediateField F Ω) (i : ℕ) : Set (localGeometricTorsion v W) :=
  {P | ∀ σ ∈ localLowerGroup v L i, localGeometricAction v W (σ.liftNormal Ω) P = P}

theorem local_geometric_fixed_card (i : ℕ) :
    Nat.card (localFixedTorsion v W i) =
      Nat.card (localGeometricFixed v W (localDivisionField v W) i) := by
  let L := localDivisionField v W
  let e := Equiv.ofBijective _ (local_torsion_map_bijective v W)
  have he : Nat.card (localFixedTorsion v W i) =
      Nat.card {P : {x : (W⁄L).toAffine.Point // p • x = 0} //
        ∀ σ ∈ localLowerGroup v L i, Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = P.val} := by
    apply Nat.card_congr
    exact ⟨fun P => ⟨⟨P.val,P.property.1⟩,P.property.2⟩,fun P => ⟨P.val.val,P.val.property,P.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [he]
  apply Nat.card_congr (Equiv.subtypeEquiv e ?_)
  intro P
  change (∀ σ ∈ localLowerGroup v L i, Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = P.val) ↔
      ∀ σ ∈ localLowerGroup v L i, localGeometricAction v W (σ.liftNormal Ω) (e P) = e P
  refine forall_congr' fun σ => imp_congr_right fun _ => ?_
  have hc : (σ.liftNormal Ω).toAlgHom.comp L.val = L.val.comp σ.toAlgHom :=
    AlgHom.ext fun x => σ.liftNormal_commutes Ω x
  rw [← (Affine.Point.map_injective (W' := W.toAffine) L.val).eq_iff]
  rw [Affine.Point.map_map]
  rw [←Subtype.val_inj]
  change _ ↔ galoisPointMap W (σ.liftNormal Ω) (Affine.Point.map (W' := W.toAffine) L.val P.val) =
    Affine.Point.map (W' := W.toAffine) L.val P.val
  unfold galoisPointMap
  rw [Affine.Point.map_map,hc]

theorem local_torsion_match (h : LocalTorsionEquivariant v W V) :
    LocalTorsionMatch v W V := by
  have hL := local_torsion_field_eq v W V h
  obtain ⟨e,he⟩ := h
  refine ⟨hL,fun i => ?_⟩
  rw [local_geometric_fixed_card,local_geometric_fixed_card,hL]
  apply Nat.card_congr (Equiv.subtypeEquiv e ?_)
  intro P
  unfold localGeometricFixed
  simp only [Set.mem_ofPred_eq, ←he, e.injective.eq_iff]

end SelmerRank.HigherRecord

