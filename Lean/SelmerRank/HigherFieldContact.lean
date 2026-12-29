import SelmerRank.HigherFieldGraphVojta
import SelmerRank.HigherAtlasProjective

/-! Base change of the integral model preserves the closure of the full
boundary and the local sections used by the truncated counting function. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem integer_projection_pullback (K : Type) [Field K] [NumberField K] :
    IsPullback (genericProjection K) (fieldProjection K) (integerProjection K) genericBase := by
  let : IsLocalization ((nonZeroDivisors ℤ).map (algebraMap ℤ (𝓞 K))) K :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) K)
  have h := CommRingCat.isPushout_of_isLocalization (algebraMap ℤ (𝓞 K)) (algebraMap ℚ K)
    (RingHom.ext_int _ _) (nonZeroDivisors ℤ)
  exact isPullback_SpecMap_of_isPushout _ _ _ _ h

theorem field_base_pullback (K : Type) [Field K] [NumberField K] (n : ℕ) :
    IsPullback (fieldGeneric K n) (pullback.fst _ _) (pullback.fst _ _) (genericEmbedding n) := by
  have h := (field_generic_pullback K n).paste_vert (integer_projection_pullback K)
  rw [←pullback.condition,←pullback.condition] at h
  exact h.of_bot (field_generic_fst K n) (genericFiber_pullback n)

theorem local_field_section_unique (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (s : fieldBase (PrimeValuationRing v) ⟶ integralFieldGraph K n)
    (hs : s ≫ pullback.snd _ _ = localIntegerProjection v)
    (hg : localGraphGeneric v ≫ s = fieldGraphLift x hx ≫ fieldGeneric K n) :
    s = localFieldSection v x hx := by
  apply pullback.hom_ext
  · rw [localFieldSection,pullback.lift_fst]
    apply localGraphSection_unique
    · apply Spec.preimage_injective
      exact CommRingCat.hom_ext (RingHom.ext_int _ _)
    · rw [←Category.assoc,hg,Category.assoc,field_generic_fst,←Category.assoc,field_graph_lift]
  · rw [localFieldSection,pullback.lift_snd,hs]


theorem integer_projection_open (K : Type) [Field K] [NumberField K] :
    UniversallyOpen (integerProjection K) := by
  have : Flat (integerProjection K) := by
    apply Flat.SpecMap_iff.mpr
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : LocallyOfFinitePresentation (integerProjection K) := by
    apply (LocallyOfFinitePresentation.SpecMap_iff _).mpr
    apply RingHom.FinitePresentation.of_finiteType.mp
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  infer_instance

theorem field_generic_image (K : Type) [Field K] [NumberField K] (n : ℕ) :
    fieldGeneric K n '' fieldFullSupport K n =
      (pullback.fst (integralToSpec n) (integerProjection K)) ⁻¹'
        (genericEmbedding n '' (show Set (scheme n) from fullSupport n)) := by
  let q := pullback.fst (integralToSpec n) (integerProjection K)
  let hp := field_base_pullback K n
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,hz,congrArg (fun f : fieldGraph K n ⟶ integralScheme n => f z)
      (field_generic_fst K n).symm⟩
  · rintro ⟨z,hz,he⟩
    obtain ⟨u,hu,hv⟩ := Scheme.Pullback.exists_preimage_pullback (f := q)
      (g := genericEmbedding n) y z he.symm
    let e := hp.isoPullback
    have h₁ : fieldGeneric K n (e.inv u) = y := by
      have ha : e.inv ≫ fieldGeneric K n = pullback.fst _ _ := by
        rw [←hp.isoPullback_hom_fst, Iso.inv_hom_id_assoc]
      exact (congrArg (fun f => f u) ha).trans hu
    have h₂ : pullback.fst (toSpec n) (fieldProjection K) (e.inv u) = z := by
      have ha : e.inv ≫ pullback.fst _ _ = pullback.snd _ _ := by
        rw [←hp.isoPullback_hom_snd,Iso.inv_hom_id_assoc]
      exact (congrArg (fun f => f u) ha).trans hv
    exact ⟨e.inv u,by change _ ∈ (show Set (scheme n) from fullSupport n); rw [h₂]; exact hz,h₁⟩


theorem field_full_closure (K : Type) [Field K] [NumberField K] (n : ℕ) :
    closure (fieldGeneric K n '' fieldFullSupport K n) =
      (pullback.fst (integralToSpec n) (integerProjection K)) ⁻¹'
        closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n)) := by
  let : UniversallyOpen (integerProjection K) := integer_projection_open K
  let q := pullback.fst (integralToSpec n) (integerProjection K)
  rw [field_generic_image]
  exact (q.isOpenMap.preimage_closure_eq_closure_preimage q.continuous _).symm

theorem field_full_hit_iff (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldFullHit v x hx ↔
    localGraphSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
      closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n)) := by
  rw [fieldFullHit,field_full_closure]
  let q := pullback.fst (integralToSpec n) (integerProjection K)
  have he := congrArg (fun f : fieldBase (PrimeValuationRing v) ⟶ integralScheme n =>
    f (IsLocalRing.closedPoint (PrimeValuationRing v))) (show localFieldSection v x hx ≫ q =
      localGraphSection v x hx from pullback.lift_fst _ _ _)
  change q (localFieldSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v))) ∈
    closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n)) ↔ _
  exact iff_of_eq (congrArg (fun p => p ∈ closure (genericEmbedding n ''
    (show Set (scheme n) from fullSupport n))) he)

theorem field_full_count_eq (v₀ : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldFullCount v₀ x hx = fullCount v₀ x hx := by
  unfold fieldFullCount fullCount
  simp_rw [field_full_hit_iff]


theorem field_full_hit_exists (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldFullHit v x hx ↔ ∃ s : fieldBase (PrimeValuationRing v) ⟶ integralFieldGraph K n,
      s ≫ pullback.snd _ _ = localIntegerProjection v ∧
      localGraphGeneric v ≫ s = fieldGraphLift x hx ≫ fieldGeneric K n ∧
      s (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
        closure (fieldGeneric K n '' fieldFullSupport K n) := by
  constructor
  · exact fun h => ⟨localFieldSection v x hx, pullback.lift_snd _ _ _, local_field_section v x hx, h⟩
  · rintro ⟨s,hs,hg,h⟩
    rw [local_field_section_unique v x hx s hs hg] at h
    exact h

theorem field_chart_reduced (K : Type) [Field K] [NumberField K] (i : SchemeChartIndex n) :
    IsReduced (pullback (chartMap i ≫ toSpec n) (fieldProjection K)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap (BaseRing n) (ChartRing i)))
  let b := Spec.map (CommRingCat.ofHom (algebraMap ℚ (BaseRing n)))
  let : IsOpenImmersion f := IsOpenImmersion.of_isLocalization (chartDenominator i)
  have he : chartMap i ≫ toSpec n = f ≫ b := by
    change _ = _ ≫ _
    unfold toSpec f b
    rw [←Spec.map_comp]
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
  let X := pullback (chartMap i ≫ toSpec n) (fieldProjection K)
  let l : X ⟶ _ := pullback.fst _ _ ≫ f
  let r : X ⟶ _ := pullback.snd _ _
  have hc : l ≫ b = r ≫ fieldProjection K := by
    rw [show l = _ ≫ f from rfl,Category.assoc,←he]
    exact pullback.condition
  let h := pivot_field_pullback K n
  let g := h.lift l r hc
  have hp' : IsPullback (g ≫ pivotBase K n) (pullback.fst _ _) (fieldProjection K) (chartMap i ≫ toSpec n) := by
    rw [show g ≫ pivotBase K n = pullback.snd _ _ from h.lift_snd _ _ _]
    exact (IsPullback.of_hasPullback _ _).flip
  let a : X ⟶ _ := pullback.fst _ _
  change IsPullback _ a _ _ at hp'
  rw [he] at hp'
  have hg : IsPullback g (pullback.fst _ _) (pivotProjection K n) f :=
    hp'.of_right (h.lift_fst _ _ _) h.flip
  let : IsOpenImmersion g := MorphismProperty.of_isPullback hg.flip inferInstance
  exact isReduced_of_isOpenImmersion g

theorem field_graph_integral (K : Type) [Field K] [NumberField K] (hn : 2 ≤ n) :
    AlgebraicGeometry.IsIntegral (fieldGraph K n) := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  constructor
  · let p : Pivot n := ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp [Fin.ext_iff]⟩
    have hd := field_pivot_dense p K hn
    have he : IsIrreducible (Set.range (fieldPivotMap K p)) := by
      rw [←Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ (fieldPivotMap K p).continuous.continuousOn
    have h := he.closure
    rw [hd.closure_range] at h
    exact (irreducibleSpace_def _).mpr h
  · let : NeZero n := ⟨by omega⟩
    let cover := Scheme.Pullback.openCoverOfLeft (atlasCover (atlas n)) (toSpec n) (fieldProjection K)
    apply (IsReduced.iff_of_openCover _ cover).mpr
    exact fun i => field_chart_reduced K i


theorem field_full_member [NeZero n] (x : Fin n → K) (hx : affine x ≠ 0) :
    graphPointK x hx ∈ fieldFullSupport K n ↔
      (∃ i, x i = 0 ∨ x i = 1) ∨ ∀ a b, x a = x b := by
  change (fieldGraphLift x hx ≫ pullback.fst _ _) (IsLocalRing.closedPoint K) ∈ fullSupport n ↔ _
  rw [field_graph_lift]
  erw [fieldGraphMorphism_apply x hx (IsLocalRing.closedPoint K)]
  change (show Model n from fieldGraphPoint x hx) ∈ fullSupport n ↔ _
  rw [fullSupport,Set.mem_union,diagonal_mem]
  constructor
  · rintro (hm | hd)
    · left
      rw [boundary,Set.mem_iUnion] at hm
      obtain ⟨i,hi⟩ := hm
      have hk : marked (affine x) := by
        refine ⟨i,fun k => ?_⟩
        have e : cubic i k ∈ (fieldProjectivePoint (affine x) hx).asHomogeneousIdeal :=
          hi (Set.mem_range_self k)
        simpa only [cubic,test,map_mul,map_sub,MvPolynomial.aeval_X] using
          (fieldProjectivePoint_mem_iff _ _ (cubic_homogeneous i k)).mp e
      simpa using (marked_segre_iff _ _ _ hx).mp hk
    · right
      intro a b
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
      let r (i : Fin n) := (∏ j ∈ Finset.univ.erase i, if k.1 j then x j else 1) *
        (directions x).tensor k.2
      have hr (i : Fin n) : r i ≠ 0 := by
        have h : affine x (slice k i (k.1 i)) ≠ 0 := by simpa [slice] using hk
        rw [affine,slice_segre] at h
        exact right_ne_zero_of_mul h
      have e := (fieldProjectivePoint_mem_iff (affine x) hx (diagonal_homogeneous a b k k)).mp
        (hd a b k k)
      simp only [diagonalQuad,diagonalTest,map_mul,map_sub,MvPolynomial.aeval_X,affine,
        slice_segre,Bool.false_eq_true,↓reduceIte,one_mul] at e
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (x a - x b) * (r a * r b) = 0 by
        unfold r
        linear_combination e)).resolve_right (mul_ne_zero (hr a) (hr b))
  · rintro (hm | hd)
    · left
      have h : marked (affine x) := (marked_segre_iff _ _ _ hx).mpr (by simpa using hm)
      obtain ⟨i,hi⟩ := h
      rw [boundary,Set.mem_iUnion]
      refine ⟨i,?_⟩
      rintro _ ⟨k,rfl⟩
      exact (fieldProjectivePoint_mem_iff (affine x) hx (cubic_homogeneous i k)).mpr
        (by simpa only [cubic,test,map_mul,map_sub,MvPolynomial.aeval_X] using hi k)
    · right
      intro a b k l
      apply (fieldProjectivePoint_mem_iff (affine x) hx (diagonal_homogeneous a b k l)).mpr
      simp only [diagonalQuad,diagonalTest,map_mul,map_sub,MvPolynomial.aeval_X,affine,
        slice_segre,Bool.false_eq_true,↓reduceIte,one_mul,hd a b]
      ring


theorem field_full_proper (K : Type) [Field K] [NumberField K] (hn : 2 ≤ n) :
    fieldFullSupport K n ≠ Set.univ := by
  let : NeZero n := ⟨by omega⟩
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let x : Fin n → K := fun i => if i = a then 2 else 3
  have h : ∀ i, x i ≠ 0 ∧ x i ≠ 1 := by
    intro i
    unfold x
    split <;> norm_num
  have he : x a ≠ x b := by
    have hb : b ≠ a := by simp [a,b,Fin.ext_iff]
    simp only [x,ite_eq_right hb,ite_eq_left rfl]
    norm_num
  have hx := graphAffine_ne_zero x h ⟨a,b,he⟩
  intro hall
  have hp : graphPointK x hx ∈ fieldFullSupport K n := hall.symm ▸ Set.mem_univ _
  rcases (field_full_member x hx).mp hp with ⟨i,hi⟩ | hd
  · exact hi.elim (h i).1 (h i).2
  · exact he (hd a b)

theorem field_full_closed (K : Type) [Field K] [NumberField K] (n : ℕ) :
    IsClosed (fieldFullSupport K n) := by
  exact (full_support_closed n).preimage (pullback.fst (toSpec n) (fieldProjection K)).continuous

theorem field_avoid_full (hn : 2 ≤ n) (Z : Set (fieldGraph K n)) (hz : IsClosed Z)
    (hp : Z ≠ Set.univ) : IsClosed (Z ∪ fieldFullSupport K n) ∧
    Z ∪ fieldFullSupport K n ≠ Set.univ := by
  let : AlgebraicGeometry.IsIntegral (fieldGraph K n) := field_graph_integral K hn
  refine ⟨hz.union (field_full_closed K n),fun he => ?_⟩
  have hc := (isPreirreducible_iff_isClosed_union_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ (fieldGraph K n)).2) Z (fieldFullSupport K n)
      hz (field_full_closed K n) he.ge
  exact hc.elim (fun h => hp (Set.eq_univ_of_univ_subset h))
    (fun h => field_full_proper K hn (Set.eq_univ_of_univ_subset h))


def GraphVojtaOffBoundary (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ v₀ : FinitePrime K, ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    ∀ τ : ℚ, 0 < τ → ∃ (Z : Set (fieldGraph K n)) (C : ℝ),
      IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (x : Fin n → K) (hx : affine x ≠ 0), graphPointK x hx ∉ Z →
        graphPointK x hx ∉ fieldFullSupport K n →
        graphHeightK ((Conductor.Diagonal.Graph.logWeight n).tensor diagonalWeight) x hx ≤
          fullCount v₀ x hx + (τ:ℝ)*graphHeightK baseWeight x hx + C

theorem graph_vojta_off_boundary : GraphVojtaOffBoundary K ↔ GraphVojtaK K := by
  constructor
  · rintro ⟨v₀,h⟩
    refine ⟨v₀,fun n _ hn τ ht => ?_⟩
    obtain ⟨Z,C,hz,hp,hh⟩ := h n hn τ ht
    have hZ := field_avoid_full (by omega) Z hz hp
    refine ⟨_,C,hZ.1,hZ.2,fun x hx he => ?_⟩
    rw [field_full_count_eq]
    exact hh x hx (fun a => he (Or.inl a)) (fun b => he (Or.inr b))
  · rintro ⟨v₀,h⟩
    refine ⟨v₀,fun n _ hn τ ht => ?_⟩
    obtain ⟨Z,C,hz,hp,hh⟩ := h n hn τ ht
    refine ⟨Z,C,hz,hp,fun x hx he _ => ?_⟩
    rw [←field_full_count_eq]
    exact hh x hx he

end SelmerRank.HigherRecord
