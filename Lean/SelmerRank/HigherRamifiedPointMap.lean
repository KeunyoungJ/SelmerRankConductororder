import SelmerRank.HigherRamifiedResidue

/-! Transport of a reduction homomorphism through a local ring map and
its induced isomorphism of residue fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem field_point_map_bijective {F L : Type} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) (h : Function.Surjective (algebraMap F L)) :
    Function.Bijective (finiteExtensionPointMap (L:=L) W) := by
  refine ⟨finiteExtensionPointMap_injective W,?_⟩
  intro Q
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some x y hx =>
    obtain ⟨a,rfl⟩ := h x
    obtain ⟨b,rfl⟩ := h y
    have hn := (W.toAffine.baseChange_nonsingular (Algebra.ofId F L).injective a b).mp hx
    exact ⟨.some a b hn,rfl⟩

variable {F L : Type} [Field F] [Field L] [Algebra F L]
    (A : ValuationSubring F) (B : ValuationSubring L)
    (f : A →+* B) (g : IsLocalRing.ResidueField A →+* IsLocalRing.ResidueField B)
    (W : WeierstrassCurve A) [W.IsElliptic]

def residuePointMap (he : ∀ a : A, g (IsLocalRing.residue A a) = IsLocalRing.residue B (f a)) :
    (W.map (IsLocalRing.residue A)).toAffine.Point →+ ((W.map f).map (IsLocalRing.residue B)).toAffine.Point :=
  letI := g.toAlgebra
  let e : (W.map (IsLocalRing.residue A))⁄(IsLocalRing.ResidueField B) =
      (W.map f).map (IsLocalRing.residue B) := by
    rw [WeierstrassCurve.baseChange,WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    exact congrArg (W.map ·) (RingHom.ext he)
  (Affine.Point.equivOfEq e).toAddMonoidHom.comp (finiteExtensionPointMap _)

omit [Algebra F L] [W.IsElliptic] in
theorem residue_point_bijective (he : ∀ a : A, g (IsLocalRing.residue A a) = IsLocalRing.residue B (f a))
    (hg : Function.Surjective g) :
    Function.Bijective (residuePointMap A B f g W he) := by
  let := g.toAlgebra
  unfold residuePointMap
  simp only [AddMonoidHom.coe_comp,AddEquiv.coe_toAddMonoidHom]
  exact (AddEquiv.bijective _).comp (field_point_map_bijective (W.map (IsLocalRing.residue A)) hg)

def liftedPointEquiv (he : ∀ a : A, algebraMap F L (a:F) = (f a:L)) :
    ((W.map A.subtype)⁄L).toAffine.Point ≃+ ((W.map f).map B.subtype).toAffine.Point :=
  Affine.Point.equivOfEq (by
    rw [WeierstrassCurve.baseChange,WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    exact congrArg (W.map ·) (RingHom.ext he))

theorem lifted_point_reduction (he : ∀ a : A, algebraMap F L (a:F) = (f a:L))
    (hr : ∀ a : A, g (IsLocalRing.residue A a) = IsLocalRing.residue B (f a))
    (hc : B.comap (algebraMap F L) = A) (Q : (W.map A.subtype).toAffine.Point) :
    pointReduction B (W.map f) (liftedPointEquiv A B f W he (finiteExtensionPointMap _ Q)) =
      residuePointMap A B f g W hr (pointReduction A W Q) := by
  let := g.toAlgebra
  cases Q with
  | zero =>
    change pointReduction B (W.map f) (liftedPointEquiv A B f W he (finiteExtensionPointMap _ 0)) =
      residuePointMap A B f g W hr (pointReduction A W 0)
    simp only [map_zero,pointReduction_zero]
  | some x y h =>
    unfold liftedPointEquiv finiteExtensionPointMap
    erw [Affine.Point.map_some,Affine.Point.equivOfEq_some]
    have hx (z : F) : algebraMap F L z ∈ B ↔ z ∈ A := by
      rw [←ValuationSubring.mem_comap,hc]
    by_cases e : x ∈ A ∧ y ∈ A
    · obtain ⟨_,h₁⟩ := pointReduction_some_integral A W h e.1 e.2
      obtain ⟨_,h₂⟩ := pointReduction_some_integral B (W.map f) _ ((hx _).mpr e.1) ((hx _).mpr e.2)
      erw [h₂,h₁]
      unfold residuePointMap finiteExtensionPointMap
      erw [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,Affine.Point.map_some,Affine.Point.equivOfEq_some,Affine.Point.some.injEq]
      exact ⟨(congrArg (IsLocalRing.residue B) (Subtype.ext (he ⟨x,e.1⟩))).trans (hr ⟨x,e.1⟩).symm,
        (congrArg (IsLocalRing.residue B) (Subtype.ext (he ⟨y,e.2⟩))).trans (hr ⟨y,e.2⟩).symm⟩
    · rw [pointReduction_some_nonintegral A W _ e,map_zero]
      exact pointReduction_some_nonintegral B (W.map f) _ (by simpa [hx] using e)

def extendedReduction (he : ∀ a : A, algebraMap F L (a:F) = (f a:L))
    (hr : ∀ a : A, g (IsLocalRing.residue A a) = IsLocalRing.residue B (f a))
    (hg : Function.Surjective g) :
    ((W.map A.subtype)⁄L).toAffine.Point →+ (W.map (IsLocalRing.residue A)).toAffine.Point :=
  ((AddEquiv.ofBijective _ (residue_point_bijective A B f g W hr hg)).symm.toAddMonoidHom).comp
    (({toFun := pointReduction B (W.map f),map_zero' := rfl,map_add' := reduction_add B (W.map f)} :
      ((W.map f).map B.subtype).toAffine.Point →+ ((W.map f).map (IsLocalRing.residue B)).toAffine.Point).comp
        (liftedPointEquiv A B f W he).toAddMonoidHom)

theorem extended_reduction_base (he : ∀ a : A, algebraMap F L (a:F) = (f a:L))
    (hr : ∀ a : A, g (IsLocalRing.residue A a) = IsLocalRing.residue B (f a))
    (hg : Function.Surjective g) (hc : B.comap (algebraMap F L) = A)
    (Q : (W.map A.subtype).toAffine.Point) :
    extendedReduction A B f g W he hr hg (finiteExtensionPointMap _ Q) = pointReduction A W Q := by
  change (AddEquiv.ofBijective _ (residue_point_bijective A B f g W hr hg)).symm
    (pointReduction B (W.map f) (liftedPointEquiv A B f W he (finiteExtensionPointMap _ Q))) = _
  rw [lifted_point_reduction A B f g W he hr hc]
  exact (AddEquiv.ofBijective _ (residue_point_bijective A B f g W hr hg)).symm_apply_apply _

theorem extended_reduction_aut [FiniteDimensional F L] [IsGalois F L]
    (he : ∀ a : A, algebraMap F L (a:F) = (f a:L))
    (hr : ∀ a : A, g (IsLocalRing.residue A a) = IsLocalRing.residue B (f a))
    (hg : Function.Surjective g) (σ : L ≃ₐ[F] L)
    (hi : ∀ x : L, σ x ∈ B ↔ x ∈ B)
    (hk : ∀ (x : L) (hx : x ∈ B) (hy : σ x ∈ B),
      IsLocalRing.residue B ⟨σ x,hy⟩ = IsLocalRing.residue B ⟨x,hx⟩)
    (Q : ((W.map A.subtype)⁄L).toAffine.Point) :
    extendedReduction A B f g W he hr hg (finiteExtensionGaloisMap _ σ Q) =
      extendedReduction A B f g W he hr hg Q := by
  unfold extendedReduction
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  congr 1
  change pointReduction B (W.map f) (liftedPointEquiv A B f W he (finiteExtensionGaloisMap _ σ Q)) =
    pointReduction B (W.map f) (liftedPointEquiv A B f W he Q)
  cases Q with
  | zero =>
    change pointReduction B _ (liftedPointEquiv A B f W he (finiteExtensionGaloisMap _ σ 0)) =
      pointReduction B _ (liftedPointEquiv A B f W he 0)
    rw [map_zero]
  | some x y h =>
    unfold finiteExtensionGaloisMap liftedPointEquiv
    erw [Affine.Point.map_some,Affine.Point.equivOfEq_some,Affine.Point.equivOfEq_some]
    by_cases e : x ∈ B ∧ y ∈ B
    · obtain ⟨_,h₁⟩ := pointReduction_some_integral B (W.map f) _ ((hi _).mpr e.1) ((hi _).mpr e.2)
      obtain ⟨_,h₂⟩ := pointReduction_some_integral B (W.map f) _ e.1 e.2
      erw [h₁,h₂,Affine.Point.some.injEq]
      exact ⟨hk x _ _,hk y _ _⟩
    · erw [pointReduction_some_nonintegral B (W.map f) _ e]
      exact pointReduction_some_nonintegral B (W.map f) _ (by simpa [hi] using e)

end SelmerRank.HigherRecord
