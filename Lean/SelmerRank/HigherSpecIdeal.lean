import SelmerRank.HigherProjectiveChart

/-! Affine ideal sheaves and factorization through a closed immersion,
including the quotient test for a nonreduced affine source. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open Scheme.IdealSheafData
variable {R S : Type} [CommRing R] [CommRing S] {X Y : Scheme.{0}}

def specIdeal (I : (fieldBase R).IdealSheafData) : Ideal R :=
  (equivOfIsAffine I).map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom

theorem spec_ideal_le_ker (I : (fieldBase R).IdealSheafData) (φ : R →+* S) :
    specIdeal I ≤ RingHom.ker φ ↔ I ≤ (Spec.map (CommRingCat.ofHom φ)).ker := by
  rw [specIdeal,Ideal.map_le_iff_le_comap,RingHom.comap_ker,Scheme.ker_of_isAffine]
  rw [←equivOfIsAffine.toOrderIso.le_iff_le]
  change _ ↔ equivOfIsAffine I ≤ equivOfIsAffine (ofIdealTop _)
  rw [←equivOfIsAffine_symm_apply,equivOfIsAffine.apply_symm_apply]
  let a := Scheme.ΓSpecIso (CommRingCat.of R)
  let b := Scheme.ΓSpecIso (CommRingCat.of S)
  have he : φ.comp a.hom.hom = b.hom.hom.comp (Spec.map (CommRingCat.ofHom φ)).appTop.hom :=
    congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)).symm
  have hk : RingHom.ker b.hom.hom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (ConcreteCategory.bijective_of_isIso b.hom).1
  rw [he,←RingHom.comap_ker,hk,←RingHom.ker_eq_comap_bot]

theorem spec_ideal_pullback_le (I : Y.IdealSheafData) (f : fieldBase R ⟶ Y) (φ : R →+* S) :
    specIdeal (I.comap f) ≤ RingHom.ker φ ↔ I ≤ (Spec.map (CommRingCat.ofHom φ) ≫ f).ker := by
  rw [spec_ideal_le_ker,Scheme.Hom.ker_comp,le_map_iff_comap_le]

theorem spec_ideal_factor (i : X ⟶ Y) [IsClosedImmersion i] (f : fieldBase R ⟶ Y) (J : Ideal R) :
    specIdeal (i.ker.comap f) ≤ J ↔
      ∃ g : fieldBase (R ⧸ J) ⟶ X, g ≫ i = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ f := by
  conv_lhs => rw [← Ideal.mk_ker (I := J),spec_ideal_pullback_le]
  constructor
  · exact fun h => ⟨_,IsClosedImmersion.lift_fac i _ h⟩
  · rintro ⟨g,hg⟩
    rw [←hg]
    exact g.le_ker_comp i


theorem spec_ideal_comap (I : (fieldBase R).IdealSheafData) (φ : R →+* S) :
    specIdeal (I.comap (Spec.map (CommRingCat.ofHom φ))) = (specIdeal I).map φ := by
  apply eq_of_forall_ge_iff
  intro J
  rw [←Ideal.mk_ker (I := J),spec_ideal_pullback_le,←Spec.map_comp,←CommRingCat.ofHom_comp]
  rw [Ideal.map_le_iff_le_comap,RingHom.comap_ker,spec_ideal_le_ker]

theorem spec_ideal_mul (I J : (fieldBase R).IdealSheafData) :
    specIdeal (I * J) = specIdeal I * specIdeal J := by
  rw [specIdeal,specIdeal,specIdeal,map_mul,Ideal.map_mul]

theorem spec_ideal_sup (I J : (fieldBase R).IdealSheafData) :
    specIdeal (I ⊔ J) = specIdeal I ⊔ specIdeal J := by
  rw [specIdeal,specIdeal,specIdeal]
  change ((equivOfIsAffine.toOrderIso) (I ⊔ J)).map _ = _
  rw [OrderIso.map_sup,Ideal.map_sup]
  rfl

def stalkIdeal (I : X.IdealSheafData) (t : X) : Ideal (X.presheaf.stalk t) :=
  specIdeal (I.comap (X.fromSpecStalk t))

theorem stalk_ideal_pullback (I : Y.IdealSheafData) (f : X ⟶ Y) (t : X) :
    stalkIdeal (I.comap f) t = (stalkIdeal I (f t)).map (f.stalkMap t).hom := by
  rw [stalkIdeal,stalkIdeal,←comap_comp,←Scheme.SpecMap_stalkMap_fromSpecStalk,comap_comp]
  exact spec_ideal_comap _ _


theorem stalk_ideal_open (I : X.IdealSheafData) (U : X.affineOpens) (t : X) (ht : t ∈ U.1) :
    stalkIdeal I t = (I.ideal U).map (X.presheaf.germ U.1 t ht).hom := by
  let e := U.2.isoSpec
  have he : Spec.map (X.presheaf.germ U.1 t ht) ≫ e.inv ≫ U.1.ι = X.fromSpecStalk t := by
    rw [←Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,Category.assoc]
    change _ ≫ e.hom ≫ e.inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc,Scheme.Opens.fromSpecStalkOfMem_ι]
  rw [stalkIdeal,←he,comap_comp]
  change specIdeal ((I.comap (e.inv ≫ U.1.ι)).comap (Spec.map (CommRingCat.ofHom
    (X.presheaf.germ U.1 t ht).hom))) = _
  rw [spec_ideal_comap]
  congr 1
  apply eq_of_forall_ge_iff
  intro J
  rw [←Ideal.mk_ker (I := J),spec_ideal_pullback_le,←Category.assoc,Scheme.Hom.ker_comp,
    le_map_iff_comap_le,Scheme.ker_of_isAffine]
  rw [←equivOfIsAffine.toOrderIso.le_iff_le]
  change equivOfIsAffine (I.comap U.1.ι) ≤ equivOfIsAffine (ofIdealTop _) ↔ _
  rw [←equivOfIsAffine_symm_apply,equivOfIsAffine.apply_symm_apply,equivOfIsAffine_apply,
    ideal_comap_of_isOpenImmersion,Scheme.Opens.ι_appIso]
  let V : X.affineOpens := ⟨U.1.ι ''ᵁ ⊤, (isAffineOpen_top U.1.toScheme).image_of_isOpenImmersion U.1.ι⟩
  have hV : U ≤ V := by
    change U.1 ≤ U.1.ι ''ᵁ ⊤
    exact U.1.ι_image_top.ge
  have hI : (I.ideal V).map U.1.topIso.hom.hom = I.ideal U := map_ideal I hV
  let I' : Ideal Γ(U.1.toScheme,⊤) := I.ideal V
  change I' ≤ _ ↔ _
  have hI' : I'.map U.1.topIso.hom.hom = I.ideal U := hI
  rw [←hI',Ideal.map_le_iff_le_comap,RingHom.comap_ker]
  have h : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ e.inv).appTop =
      e.inv.appTop ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop := rfl
  rw [h]
  have h' := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hc : e.inv.appTop ≫ (Scheme.ΓSpecIso Γ(X,U.1)).hom = U.1.topIso.hom := by
    rw [←cancel_mono U.1.topIso.inv,Category.assoc,←Scheme.Opens.toSpecΓ_appTop]
    change e.inv.appTop ≫ e.hom.appTop = _
    rw [←Scheme.Hom.comp_appTop,e.hom_inv_id,U.1.topIso.hom_inv_id]
    simp
  have h'' : U.1.topIso.hom ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) =
      (e.inv.appTop ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop) ≫
        (Scheme.ΓSpecIso _).hom := by
    rw [Category.assoc,h',←Category.assoc]
    erw [hc]
  have he' : (Ideal.Quotient.mk J).comp U.1.topIso.hom.hom =
      (Scheme.ΓSpecIso _).hom.hom.comp (e.inv.appTop ≫
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop).hom :=
    congrArg CommRingCat.Hom.hom h''
  rw [he',←RingHom.comap_ker]
  have hk : RingHom.ker (Scheme.ΓSpecIso (CommRingCat.of (Γ(X,U.1) ⧸ J))).hom.hom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (ConcreteCategory.bijective_of_isIso _).1
  rw [hk,←RingHom.ker_eq_comap_bot]


theorem stalk_ideal_mul (I J : X.IdealSheafData) (t : X) :
    stalkIdeal (I * J) t = stalkIdeal I t * stalkIdeal J t := by
  obtain ⟨_,⟨U,hU,rfl⟩,ht,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ t) isOpen_univ
  let V : X.affineOpens := ⟨U,hU⟩
  rw [stalk_ideal_open _ V t ht,stalk_ideal_open I V t ht,stalk_ideal_open J V t ht,
    ideal_mul,Pi.mul_apply,Ideal.map_mul]

theorem stalk_ideal_ext (I J : X.IdealSheafData) (h : ∀ t, stalkIdeal I t = stalkIdeal J t) :
    I = J := by
  apply Scheme.IdealSheafData.ext
  funext U
  apply U.2.ideal_ext_iff.mpr
  intro t ht
  rw [←stalk_ideal_open I U t ht,←stalk_ideal_open J U t ht,h]

theorem ideal_comap_mul (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    (I * J).comap f = I.comap f * J.comap f := by
  apply stalk_ideal_ext
  intro t
  rw [stalk_ideal_pullback,stalk_ideal_mul,stalk_ideal_mul,stalk_ideal_pullback,
    stalk_ideal_pullback,Ideal.map_mul]

end SelmerRank.HigherRecord
