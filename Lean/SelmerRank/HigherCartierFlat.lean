import SelmerRank.HigherCartierOpen

/-! Pulling the Cartier universal property back along a flat map,
including non-integral test objects. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Scheme.IdealSheafData
variable {X Y Z W : Scheme.{0}}

theorem flat_regular_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (h : φ.Flat)
    (x : R) (hx : x ∈ nonZeroDivisors R) : φ x ∈ nonZeroDivisors S := by
  let : Algebra R S := φ.toAlgebra
  let : Module.Flat R S := h
  have hr : IsSMulRegular R x := (isRegular_iff_mem_nonZeroDivisors.mpr hx).left
  apply isRegular_iff_mem_nonZeroDivisors.mp
  apply (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr
  have he : IsSMulRegular S x := hr.of_flat
  change Function.Injective (fun y => φ x * y)
  change Function.Injective (fun y : S => x • y) at he
  simpa only [Algebra.smul_def,RingHom.algebraMap_toAlgebra] using he

theorem affine_cartier_flat (I : Y.IdealSheafData) (h : affineCartier I) (f : X ⟶ Y) [Flat f] :
    affineCartier (I.comap f) := by
  intro t
  obtain ⟨U,ht,a,ha,he⟩ := h (f t)
  obtain ⟨_,⟨V,hV,rfl⟩,ht',hb⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open ht (f ⁻¹ᵁ U.1).2
  let V' : X.affineOpens := ⟨V,hV⟩
  refine ⟨V',ht',_,flat_regular_map _ (f.flat_appLE U.2 hV hb) a ha,?_⟩
  rw [affine_ideal_pullback f I U V' hb,he,Ideal.map_span,Set.image_singleton]


theorem cartier_flat_base_change {π : X ⟶ Y} {p : W ⟶ X} {q : W ⟶ Z}
    {f : Z ⟶ Y} [Flat f] (I : Y.IdealSheafData) (h : CartierUniversal I π)
    (sq : IsPullback p q π f) : CartierUniversal (I.comap f) q := by
  have hp : Flat p := MorphismProperty.of_isPullback sq.flip inferInstance
  constructor
  · rw [←comap_comp,←sq.w,comap_comp]
    exact affine_cartier_flat _ h.isCartier p
  · intro T a ha
    rw [←comap_comp] at ha
    obtain ⟨u,hu,hu'⟩ := h.universal (a ≫ f) ha
    refine ⟨sq.lift u a hu,sq.lift_snd _ _ _,fun v hv => ?_⟩
    apply sq.hom_ext
    · rw [sq.lift_fst]
      apply hu'
      rw [Category.assoc,sq.w,←Category.assoc,hv]
    · rw [sq.lift_snd,hv]


theorem cartier_base_pullback {S U : Scheme.{0}} (p : Y ⟶ S) (f : U ⟶ S) [Flat f]
    (I : Y.IdealSheafData) {π : X ⟶ Y} (h : CartierUniversal I π) :
    ∃ g : pullback (π ≫ p) f ⟶ pullback p f,
      IsPullback (pullback.fst _ _) g π (pullback.fst p f) ∧
      g ≫ pullback.snd p f = pullback.snd _ _ ∧
      CartierUniversal (I.comap (pullback.fst p f)) g := by
  let r := pullback.fst (π ≫ p) f
  let s := pullback.snd (π ≫ p) f
  have e : (r ≫ π) ≫ p = s ≫ f := by rw [Category.assoc]; exact pullback.condition
  let g := pullback.lift (r ≫ π) s e
  have he : g ≫ pullback.fst p f = r ≫ π := pullback.lift_fst _ _ _
  have hs : g ≫ pullback.snd p f = s := pullback.lift_snd _ _ _
  have hs' : IsPullback (g ≫ pullback.snd p f) r f (π ≫ p) := by
    rw [hs]
    exact (IsPullback.of_hasPullback _ _).flip
  have sq := (hs'.of_right he (IsPullback.of_hasPullback p f).flip).flip
  exact ⟨g,sq,hs,cartier_flat_base_change I h sq⟩

theorem cartier_diagonal_pullback (δ : W ⟶ X) [IsClosedImmersion δ] (p : X ⟶ Y)
    (f : Z ⟶ Y) :
    ∃ d : pullback (δ ≫ p) f ⟶ pullback p f, IsClosedImmersion d ∧
      IsPullback (pullback.fst _ _) d δ (pullback.fst p f) ∧
      d.ker = δ.ker.comap (pullback.fst p f) := by
  let r := pullback.fst (δ ≫ p) f
  let s := pullback.snd (δ ≫ p) f
  have e : (r ≫ δ) ≫ p = s ≫ f := by rw [Category.assoc]; exact pullback.condition
  let d := pullback.lift (r ≫ δ) s e
  have he : d ≫ pullback.fst p f = r ≫ δ := pullback.lift_fst _ _ _
  have hs : d ≫ pullback.snd p f = s := pullback.lift_snd _ _ _
  have hs' : IsPullback (d ≫ pullback.snd p f) r f (δ ≫ p) := by
    rw [hs]
    exact (IsPullback.of_hasPullback _ _).flip
  have sq := (hs'.of_right he (IsPullback.of_hasPullback p f).flip).flip
  have hc : IsClosedImmersion d := MorphismProperty.of_isPullback sq inferInstance
  refine ⟨d,hc,sq,?_⟩
  rw [←ker_fst_of_isClosedImmersion,←sq.flip.isoPullback_hom_fst,Scheme.Hom.ker_comp,
    Scheme.Hom.ker_eq_bot,map_bot]


theorem cartier_double_base {S U : Scheme.{0}} (p : Y ⟶ S) (f : U ⟶ S) [Flat f]
    (I : Y.IdealSheafData) {π : X ⟶ Y} (h : CartierUniversal I π)
    (δ : W ⟶ X) [IsClosedImmersion δ] {q : Z ⟶ X} (h' : CartierUniversal δ.ker q) :
    ∃ (g : pullback (π ≫ p) f ⟶ pullback p f)
      (d : pullback (δ ≫ π ≫ p) f ⟶ pullback (π ≫ p) f)
      (r : pullback (q ≫ π ≫ p) f ⟶ pullback (π ≫ p) f),
      IsClosedImmersion d ∧
      d.ker = δ.ker.comap (pullback.fst _ _) ∧
      CartierUniversal (I.comap (pullback.fst p f)) g ∧ CartierUniversal d.ker r ∧
      IsPullback (pullback.fst _ _) (r ≫ g) (q ≫ π) (pullback.fst p f) ∧
      r ≫ g ≫ pullback.snd p f = pullback.snd _ _ := by
  obtain ⟨g,hg,hs,hg'⟩ := cartier_base_pullback p f I h
  obtain ⟨d,hd,_,he⟩ := cartier_diagonal_pullback δ (π ≫ p) f
  obtain ⟨r,hr,hr',hr''⟩ := cartier_base_pullback (π ≫ p) f δ.ker h'
  refine ⟨g,d,r,hd,he,hg',he.symm ▸ hr'',(hr.flip.paste_horiz hg.flip).flip,?_⟩
  rw [hs,hr']

end SelmerRank.HigherRecord
