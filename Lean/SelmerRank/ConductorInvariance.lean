import SelmerRank.CoordinateChange
import SelmerRank.ActualConductor

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Filter
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable (W : WeierstrassCurve (LocalField v)) [W.IsElliptic]
variable (C : VariableChange (LocalField v))

theorem localDivisionField_change_le :
    localDivisionField v (C • W) ≤ localDivisionField v W := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z ⟨x,y,h,ht,hz⟩
  let L := localDivisionField v W
  let B := AlgebraicClosure (LocalField v)
  let u := algebraMap (LocalField v) B (C.u:LocalField v)
  let r := algebraMap (LocalField v) B C.r
  let s := algebraMap (LocalField v) B C.s
  let t := algebraMap (LocalField v) B C.t
  have hu : u ≠ 0 := (map_ne_zero_iff _ (algebraMap (LocalField v) B).injective).mpr C.u.ne_zero
  obtain ⟨h',he⟩ := pointChangeOver_some W C h
  have ht' : auxiliaryPrime v • Affine.Point.some (u^2*x+r) (u^3*y+u^2*s*x+t) h' = 0 := by
    rw [← he,← map_nsmul,ht,map_zero]
  have hx : u^2*x+r ∈ L :=
    IntermediateField.subset_adjoin _ _ ⟨_,_,h',ht',Or.inl rfl⟩
  have hy : u^3*y+u^2*s*x+t ∈ L :=
    IntermediateField.subset_adjoin _ _ ⟨_,_,h',ht',Or.inr rfl⟩
  have hu' : u ∈ L := L.algebraMap_mem _
  have hr : r ∈ L := L.algebraMap_mem _
  have hs : s ∈ L := L.algebraMap_mem _
  have ht0 : t ∈ L := L.algebraMap_mem _
  have hx' : x ∈ L := by
    have hh := L.div_mem (L.sub_mem hx hr) (L.pow_mem hu' 2)
    convert hh using 1
    field_simp; ring
  have hy' : y ∈ L := by
    have hh := L.div_mem (L.sub_mem (L.sub_mem hy ht0) (L.mul_mem (L.mul_mem (L.pow_mem hu' 2) hs) hx'))
      (L.pow_mem hu' 3)
    convert hh using 1
    field_simp; ring
  exact hz.elim (fun he => he.symm ▸ hx') (fun he => he.symm ▸ hy')

theorem localDivisionField_change :
    localDivisionField v (C • W) = localDivisionField v W := by
  apply le_antisymm (localDivisionField_change_le v W C)
  have h := localDivisionField_change_le v (C • W) C⁻¹
  rwa [inv_smul_smul] at h

def fixedTorsionAt (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v))) (i : ℕ)
    (W : WeierstrassCurve (LocalField v)) : Set (W.toAffine.baseChange L).Point :=
  {P | auxiliaryPrime v • P = 0 ∧ ∀ σ ∈ localLowerGroup v L i,
    Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = P}

theorem fixedTorsionAt_change_card
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v))) (i : ℕ) :
    Nat.card (fixedTorsionAt v L i (C • W)) = Nat.card (fixedTorsionAt v L i W) := by
  let e := pointChangeOver W C L
  apply Nat.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro P
  unfold fixedTorsionAt
  simp only [Set.mem_ofPred_eq]
  change (auxiliaryPrime v • P = 0 ∧ ∀ σ ∈ localLowerGroup v L i,
    Affine.Point.map (W' := (C • W).toAffine) σ.toAlgHom P = P) ↔
    auxiliaryPrime v • e P = 0 ∧ ∀ σ ∈ localLowerGroup v L i,
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom (e P) = e P
  constructor
  · rintro ⟨ht,hfix⟩
    refine ⟨by rw [← map_nsmul,ht,map_zero],?_⟩
    intro σ hσ
    rw [← pointChangeOver_map W C σ.toAlgHom P,hfix σ hσ]
  · rintro ⟨ht,hfix⟩
    refine ⟨e.injective (by rw [map_nsmul,ht,map_zero]),?_⟩
    intro σ hσ
    apply e.injective
    rw [pointChangeOver_map W C σ.toAlgHom P,hfix σ hσ]

theorem localFixedTorsion_change_card (i : ℕ) :
    Nat.card (localFixedTorsion v (C • W) i) = Nat.card (localFixedTorsion v W i) := by
  change Nat.card (fixedTorsionAt v (localDivisionField v (C • W)) i (C • W)) =
    Nat.card (fixedTorsionAt v (localDivisionField v W) i W)
  rw [localDivisionField_change v W C,fixedTorsionAt_change_card v W C]

theorem localSwanTerm_change (i : ℕ) :
    localSwanTerm v (C • W) i = localSwanTerm v W i := by
  unfold localSwanTerm
  rw [localFixedTorsion_change_card v W C,localDivisionField_change v W C]

theorem isLocalSwan_change (s : ℕ) :
    IsLocalSwan v (C • W) s ↔ IsLocalSwan v W s := by
  unfold IsLocalSwan
  simp only [localFixedTorsion_change_card v W C,localSwanTerm_change v W C]
  rw [localDivisionField_change v W C]

theorem hasLocalExponent_change (f : ℕ) :
    HasLocalExponent v (C • W) f ↔ HasLocalExponent v W f := by
  constructor
  · rintro ⟨_,h⟩
    refine ⟨W.Δ'.ne_zero,?_⟩
    intro D hd
    have he : (D*C⁻¹) • (C • W) = D • W := by rw [mul_smul,inv_smul_smul]
    have hh := h (D*C⁻¹) (he.symm ▸ hd)
    rw [he] at hh
    exact ⟨hh.1,hh.2.1,fun ha => by
      obtain ⟨s,hs,hf⟩ := hh.2.2 ha
      exact ⟨s,(isLocalSwan_change v W C s).mp hs,hf⟩⟩
  · rintro ⟨_,h⟩
    refine ⟨(C • W).Δ'.ne_zero,?_⟩
    intro D hd
    have he : (D*C) • W = D • (C • W) := mul_smul D C W
    have hh := h (D*C) (he.symm ▸ hd)
    rw [he] at hh
    exact ⟨hh.1,hh.2.1,fun ha => by
      obtain ⟨s,hs,hf⟩ := hh.2.2 ha
      exact ⟨s,(isLocalSwan_change v W C s).mpr hs,hf⟩⟩

theorem localConductorExponent_change (h : LocalConductorInput K) :
    localConductorExponent v h (C • W) = localConductorExponent v h W :=
  HasLocalExponent.unique v
    ((hasLocalExponent_change v W C _).mp (localConductorExponent_spec v h _ (C • W).Δ'.ne_zero).1)
    (localConductorExponent_spec v h W W.Δ'.ne_zero).1

theorem actualConductor_representative (h : LocalConductorInput K) (E : IsoClass K)
    (p : Pair K) (hp : Quotient.mk (scale K 2) p = E) :
    (actualConductorData h).exponent E v =
      localConductorExponent v h ((shortCurve p)⁄(LocalField v)) := by
  obtain ⟨D,hD⟩ := localClassCurve_change v hp
  let W := localClassCurve v E
  let : W.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (localClassCurve_disc_ne_zero v E))
  rw [actualConductor_exponent_eq,← hD,localConductorExponent_change v W D]

end SelmerRank
