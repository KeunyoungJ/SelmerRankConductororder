import SelmerRank.HigherFieldVojtaCount
import SelmerRank.HigherAtlasBoundary

/-! The integral model for the full graph boundary, including
the diagonal component, with its reduced generic fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph

theorem generic_affine_reduced (R : CommRingCat) [_root_.IsReduced R]
    (f : Spec R ⟶ integerBase) : IsReduced (pullback f genericBase) := by
  let h := (Spec.preimage f).hom
  let M := (nonZeroDivisors ℤ).map h
  let S := Localization M
  let u : ℚ →+* S := IsLocalization.lift
    (S := ℚ) (g := (algebraMap (↑R : Type) S).comp h)
    (fun m : nonZeroDivisors ℤ =>
      IsLocalization.map_units S ⟨h m,Submonoid.mem_map_of_mem h m.property⟩)
  let := u.toAlgebra
  have he := CommRingCat.isPushout_of_isLocalization (R := ℤ) (Rₘ := ℚ) (S := ↑R) (Sₘ := S)
    h u (RingHom.ext_int _ _) (nonZeroDivisors ℤ)
  have H : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap (↑R : Type) S)))
      (Spec.map (CommRingCat.ofHom u)) f genericBase := by
    rw [← show Spec.map (CommRingCat.ofHom h) = f from Spec.map_preimage f]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ he
  have : IsReduced (Spec (CommRingCat.of S)) := inferInstance
  exact isReduced_of_isOpenImmersion H.isoPullback.inv

theorem generic_fiber_reduced {Y : Scheme.{0}} [IsReduced Y]
    (f : Y ⟶ integerBase) : IsReduced (pullback f genericBase) := by
  let cover := Scheme.Pullback.openCoverOfLeft Y.affineOpenCover.openCover f genericBase
  apply (IsReduced.iff_of_openCover _ cover).mpr
  intro i
  let k : Y.affineOpenCover.I₀ := i
  let R := Y.affineOpenCover.X k
  let j : Spec R ⟶ Y := Y.affineOpenCover.f k
  let : IsOpenImmersion j := Y.affineOpenCover.openCover.map_prop k
  let : _root_.IsReduced R := (affine_isReduced_iff R).mp (isReduced_of_isOpenImmersion j)
  exact generic_affine_reduced R (j ≫ f)

def integralFullIdeal (n : ℕ) : (integralScheme n).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨integralFull n,integral_full_closed n⟩

theorem integral_full_range (n : ℕ) :
    genericEmbedding n ⁻¹' Set.range (integralFullIdeal n).subschemeι =
      Set.range (fullIdeal n).subschemeι := by
  rw [(integralFullIdeal n).range_subschemeι,full_range]
  ext x
  change genericEmbedding n x ∈ integralBoundary n ∪ integralDiagonal n ↔
    x ∈ boundary n ∪ diagonalSupport n
  exact or_congr (show x ∈ genericEmbedding n ⁻¹' integralBoundary n ↔ _ by rw [genericEmbedding_boundary]; exact Iff.rfl)
    (generic_diagonal x)

theorem full_model_pullback (n : ℕ) :
    ∃ g : (fullIdeal n).subscheme ⟶ (integralFullIdeal n).subscheme,
      IsPullback (fullIdeal n).subschemeι g (genericEmbedding n) (integralFullIdeal n).subschemeι := by
  let a := (fullIdeal n).subschemeι
  let b := (integralFullIdeal n).subschemeι
  let f := genericEmbedding n
  let X := pullback f b
  let i : X ⟶ scheme n := pullback.fst _ _
  let j : X ⟶ _ := pullback.snd _ _
  have hp : IsPullback j (i ≫ toSpec n) (b ≫ integralToSpec n) genericBase :=
    ((IsPullback.of_hasPullback f b).paste_horiz (genericFiber_pullback n).flip).flip
  let : IsReduced (integralFullIdeal n).subscheme := vanish_reduced ⟨_,integral_full_closed n⟩
  let : IsReduced (pullback (b ≫ integralToSpec n) genericBase) := generic_fiber_reduced _
  let : IsReduced X := isReduced_of_isOpenImmersion hp.isoPullback.hom
  let : IsReduced (fullIdeal n).subscheme := full_reduced n
  have hker : i.ker = a.ker := by
    have eq_ker {Y : Scheme.{0}} [IsReduced Y] (f : Y ⟶ scheme n) :
        f.ker = Scheme.IdealSheafData.vanishingIdeal f.ker.support := by
      have hb : Scheme.IdealSheafData.vanishingIdeal (X:=Y) ⊤ = ⊥ := by
        rw [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot]
      rw [←Scheme.IdealSheafData.map_bot,←hb,Scheme.IdealSheafData.map_vanishingIdeal]
      congr 1
    rw [eq_ker i,eq_ker a]
    congr 1
    apply TopologicalSpace.Closeds.ext
    rw [Scheme.Hom.support_ker,Scheme.Hom.support_ker]
    exact congrArg closure ((Scheme.Pullback.range_fst f b).trans (integral_full_range n))
  let e := IsClosedImmersion.lift i a hker.le
  have he : e ≫ i = a := IsClosedImmersion.lift_fac _ _ _
  refine ⟨e ≫ j,isPullback_of_isClosedImmersion _ _ _ _ ?_ ?_⟩
  · change a ≫ f = _
    rw [←he,Category.assoc,show i ≫ f = j ≫ b from pullback.condition,←Category.assoc]
  · rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    exact hker

def fullVojtaModel (n : ℕ) : Vojta.Model (toSpec n) (fullIdeal n) where
  space := integralScheme n
  base := integralToSpec n
  proper := integral_proper n
  generic := genericEmbedding n
  fibre := genericFiber_pullback n
  divisor := integralFullIdeal n
  boundary := full_model_pullback n


variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem full_model_hit (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldModelHit (fullVojtaModel n) (fieldGraphMorphism x hx) v ↔ fieldFullHit v x hx := by
  unfold fieldModelHit
  change (∃ s : fieldBase (PrimeValuationRing v) ⟶ integralScheme n,
    localGraphGeneric v ≫ s = fieldGraphMorphism x hx ≫ genericEmbedding n ∧
    s (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
      closure (genericEmbedding n '' Set.range (fullIdeal n).subschemeι)) ↔ _
  rw [full_range,field_full_hit_iff]
  constructor
  · rintro ⟨s,hs,hm⟩
    have hq : s ≫ integralToSpec n = Spec.map (CommRingCat.ofHom (Int.castRingHom _)) := by
      apply Spec.preimage_injective
      exact CommRingCat.hom_ext (RingHom.ext_int _ _)
    rw [←localGraphSection_unique v x hx s hq hs]
    exact hm
  · intro h
    exact ⟨localGraphSection v x hx,localGraphSection_generic v x hx,h⟩

theorem full_model_count (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldModelCount (fullVojtaModel n) (fieldGraphMorphism x hx) = fieldModelFullCount x hx := by
  unfold fieldModelCount fieldModelFullCount
  exact congrArg finsum (funext fun v => by
    simp only [full_model_hit,model_boundary_hit])

theorem full_graph_vojta (h : OpenAITheoremAForFixedExtension K) (v₀ : FinitePrime K) :
    GraphVojtaOffBoundary K := by
  refine ⟨v₀,fun n _ hn τ hτ => ?_⟩
  have hn' : 2 ≤ n := by omega
  obtain ⟨Z,C,hZ,hp,_,he⟩ := h (toSpec n) (fullIdeal n) n (full_vojta_pair hn')
    (fullVojtaModel n) (atlas n) _ _ (full_difference_canonical hn') (base_difference_big n) τ hτ
  let q := pullback.fst (toSpec n) (fieldProjection K)
  have hq : Function.Surjective q := by
    let : Surjective (fieldProjection K) := ⟨fun x => ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩⟩
    let : Surjective q := inferInstanceAs (Surjective (pullback.fst (toSpec n) (fieldProjection K)))
    exact q.surjective
  refine ⟨q ⁻¹' Z,C + Real.log (primeNorm v₀),hZ.preimage q.continuous,
    fun ht => hp (Set.eq_univ_of_forall fun p => ?_),fun x hx hz ho => ?_⟩
  · obtain ⟨y,rfl⟩ := hq p
    exact show y ∈ q ⁻¹' Z from ht.symm ▸ Set.mem_univ _
  · have hp' : (fieldGraphMorphism x hx) (IsLocalRing.closedPoint K) ∉ Z := by
      rw [←field_graph_lift]
      exact hz
    have hp₁ := he (fieldGraphMorphism x hx) (fieldGraphMorphism_over x hx) hp'
    rw [full_model_count] at hp₁
    rw [graph_height_K,graph_height_K,←field_full_count_eq]
    linarith [field_model_count_bound v₀ x hx ho]

theorem full_graph_of_absolute (h : AbsolutePointHeightBound K) :
    GraphVojtaOffBoundary K :=
  full_graph_vojta (fixedExtension_of_supportBound (support_bound_of_absolute h))
    (Classical.choice finitePrime_nonempty)

end SelmerRank.HigherRecord
