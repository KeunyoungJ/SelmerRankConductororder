import SelmerRank.HigherFieldBlowup
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.RingTheory.Unramified.Field

/-! Reducedness of the base-changed boundary and algebraicity on
function fields for the finite separable change of constants. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {T Y : Scheme.{0}}

theorem field_projection_etale (K : Type) [Field K] [NumberField K] : Etale (fieldProjection K) := by
  let : Algebra.FormallyUnramified ℚ K := Algebra.FormallyUnramified.of_isSeparable ℚ K
  rw [Etale.iff_flat_and_formallyUnramified]
  refine ⟨?_,?_,?_⟩
  · apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat ℚ K))
  · apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.formallyUnramified_algebraMap.mpr inferInstance
  · apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp (inferInstanceAs (Algebra.FiniteType ℚ K)))

theorem etale_affine_reduced {L : Type} [Field L] (R : CommRingCat)
    (f : Spec R ⟶ fieldBase L) [Etale f] : IsReduced (Spec R) := by
  let φ := Spec.preimage f
  have he : Etale (Spec.map φ) := by rw [show Spec.map φ = f from Spec.map_preimage _]; infer_instance
  have hφ : φ.hom.Etale := HasRingHomProperty.Spec_iff.mp he
  let : Algebra L R := φ.hom.toAlgebra
  have h : Algebra.Etale L R := RingHom.etale_algebraMap.mp hφ
  exact (affine_isReduced_iff _).mpr (Algebra.FormallyUnramified.isReduced_of_field L _)

theorem etale_field_reduced {L : Type} [Field L] (f : T ⟶ fieldBase L) [Etale f] :
    IsReduced T := by
  apply (IsReduced.iff_of_openCover _ T.affineCover).mpr
  intro i
  let : IsOpenImmersion (T.affineCover.f i) := inferInstance
  let : Etale (T.affineCover.f i ≫ f) := inferInstance
  exact @etale_affine_reduced L _ _ (T.affineCover.f i ≫ f) ‹_›

theorem etale_geometrically_reduced (f : T ⟶ Y) [Etale f] :
    GeometricallyReduced f := by
  constructor
  intro L _ y Z a b h
  let : Etale b := MorphismProperty.of_isPullback h inferInstance
  exact etale_field_reduced b


theorem field_projection_dominant (K : Type) [Field K] [NumberField K] (n : ℕ) :
    IsDominant (pullback.fst (toSpec n) (fieldProjection K)) := by
  let : Surjective (fieldProjection K) := ⟨fun x => ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩⟩
  let : Surjective (pullback.fst (toSpec n) (fieldProjection K)) := inferInstance
  infer_instance

theorem field_reduced_pullback {Y : Scheme.{0}} (p : Y ⟶ rationalBase)
    [IsLocallyNoetherian Y] [IsReduced Y] (K : Type) [Field K] [NumberField K] :
    IsReduced (pullback p (fieldProjection K)) := by
  let : Etale (fieldProjection K) := field_projection_etale K
  let : GeometricallyReduced (fieldProjection K) := etale_geometrically_reduced _
  infer_instance

theorem field_ideal_reduced (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (I : (scheme n).IdealSheafData) [IsReduced I.subscheme] :
    IsReduced (I.comap (pullback.fst (toSpec n) (fieldProjection K))).subscheme := by
  let p := pullback.fst (toSpec n) (fieldProjection K)
  let i := I.subschemeι
  let : IsProper (toSpec n) := Conductor.Diagonal.Graph.proper n
  let : IsLocallyNoetherian (scheme n) := LocallyOfFiniteType.isLocallyNoetherian (toSpec n)
  let : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  let : IsReduced (pullback (i ≫ toSpec n) (fieldProjection K)) := field_reduced_pullback _ K
  let h := ((IsPullback.of_hasPullback p i).paste_horiz
    (IsPullback.of_hasPullback (toSpec n) (fieldProjection K)).flip).flip
  let : IsReduced (pullback p i) := isReduced_of_isOpenImmersion h.isoPullback.hom
  exact isReduced_of_isOpenImmersion (I.comapIso p).hom

theorem field_full_reduced (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n] :
    IsReduced ((fullIdeal n).comap (pullback.fst (toSpec n) (fieldProjection K))).subscheme := by
  let : IsReduced (fullIdeal n).subscheme := full_reduced n
  exact field_ideal_reduced K n _


theorem field_full_radical (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n] :
    let I := (fullIdeal n).comap (pullback.fst (toSpec n) (fieldProjection K))
    I = Scheme.IdealSheafData.vanishingIdeal I.support := by
  intro I
  let : IsReduced I.subscheme := field_full_reduced K n
  have h : Scheme.IdealSheafData.vanishingIdeal (X := I.subscheme) ⊤ = ⊥ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot]
  have he : I.subschemeι.ker = Scheme.IdealSheafData.vanishingIdeal
      (.closure (I.subschemeι '' (⊤ : TopologicalSpace.Closeds I.subscheme))) := by
    rw [← Scheme.IdealSheafData.map_bot,← h,Scheme.IdealSheafData.map_vanishingIdeal]
  rw [←Scheme.IdealSheafData.ker_subschemeι I]
  rw [he]
  congr 1

theorem field_projection_generic (K : Type) [Field K] [NumberField K] [NeZero n] (hn : 2 ≤ n) :
    let : AlgebraicGeometry.IsIntegral (fieldGraph K n) := field_graph_integral K hn
    let : AlgebraicGeometry.IsIntegral (scheme n) := integral hn
    pullback.fst (toSpec n) (fieldProjection K) (genericPoint (fieldGraph K n)) =
      genericPoint (scheme n) := by
  intro hT hY
  let p := pullback.fst (toSpec n) (fieldProjection K)
  let : IsDominant p := field_projection_dominant K n
  symm
  apply (genericPoint_spec (scheme n)).eq
  apply Set.eq_univ_of_univ_subset
  rw [←p.denseRange.closure_eq]
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨x,rfl⟩
  exact (genericPoint_specializes x).map p.continuous |>.mem_closure


theorem etale_stalk_separable {A B : Type} [Field A] [Field B] (f : A →+* B)
    (h : f.EssFiniteType) (hu : f.FormallyUnramified) :
    let : Algebra A B := f.toAlgebra
    Algebra.IsSeparable A B := by
  intro _
  let : Algebra.EssFiniteType A B := by
    rw [←RingHom.essFiniteType_algebraMap,RingHom.algebraMap_toAlgebra]
    exact h
  let : Algebra.FormallyUnramified A B := by
    rw [←RingHom.formallyUnramified_algebraMap,RingHom.algebraMap_toAlgebra]
    exact hu
  exact Algebra.FormallyUnramified.isSeparable _ _

theorem field_projection_separable (K : Type) [Field K] [NumberField K] [NeZero n] (hn : 2 ≤ n) :
    let : AlgebraicGeometry.IsIntegral (fieldGraph K n) := field_graph_integral K hn
    let : AlgebraicGeometry.IsIntegral (scheme n) := integral hn
    let p := pullback.fst (toSpec n) (fieldProjection K)
    let t := genericPoint (fieldGraph K n)
    ∃ f : (scheme n).functionField →+* (fieldGraph K n).functionField,
      (let : Algebra (scheme n).functionField (fieldGraph K n).functionField := f.toAlgebra
       Algebra.IsSeparable (scheme n).functionField (fieldGraph K n).functionField) ∧
      ∃ he : p t = genericPoint (scheme n), f =
        ((p.stalkMap t).hom.comp ((scheme n).presheaf.stalkCongr (Inseparable.of_eq he.symm)).hom.hom) := by
  intro hT hY p t
  let : Etale (fieldProjection K) := field_projection_etale K
  let : Etale p := inferInstanceAs (Etale (pullback.fst (toSpec n) (fieldProjection K)))
  have he : p t = genericPoint (scheme n) := field_projection_generic K hn
  let b := ((scheme n).presheaf.stalkCongr (Inseparable.of_eq he.symm)).hom
  let f : (scheme n).functionField →+* (fieldGraph K n).functionField := (p.stalkMap t).hom.comp b.hom
  refine ⟨f,?_,he,rfl⟩
  apply etale_stalk_separable
  · exact (RingHom.FiniteType.of_surjective b.hom
      (ConcreteCategory.bijective_of_isIso b).2).essFiniteType.comp (LocallyOfFiniteType.stalkMap p t)
  · exact (RingHom.FormallyUnramified.of_surjective (f := b.hom)
      (ConcreteCategory.bijective_of_isIso b).2).comp (FormallyUnramified.stalkMap p t)

end SelmerRank.HigherRecord
