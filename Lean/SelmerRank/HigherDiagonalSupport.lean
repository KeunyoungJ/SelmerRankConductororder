import SelmerRank.HigherDiagonalPresentation

/-! The inverse image of the diagonal in the product of projective
lines, expressed in the Segre coordinates of the graph. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {n : ℕ} {R : Type} [CommRing R]

def diagonalTest (v : Index n → R) (a b : Fin n) (k l : Index n) : R :=
  v (slice k a true) * v (slice l b false) - v (slice k a false) * v (slice l b true)

def diagonalQuad (R : Type) [CommRing R] (a b : Fin n) (k l : Index n) :
    MvPolynomial (Index n) R := diagonalTest X a b k l

theorem diagonal_homogeneous (a b : Fin n) (k l : Index n) :
    (diagonalQuad R a b k l).IsHomogeneous 2 :=
  ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))

def diagonalSupport (n : ℕ) : Set (Model n) :=
  Subtype.val ⁻¹' ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Index n) ℚ)
    (Set.range (fun z : Fin n × Fin n × Index n × Index n =>
      diagonalQuad ℚ z.1 z.2.1 z.2.2.1 z.2.2.2))

theorem diagonal_closed (n : ℕ) : IsClosed (diagonalSupport n) :=
  (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage continuous_subtype_val

theorem diagonal_mem (x : Model n) :
    x ∈ diagonalSupport n ↔ ∀ a b k l, diagonalQuad ℚ a b k l ∈ x.val.asHomogeneousIdeal := by
  rw [diagonalSupport,Set.mem_preimage]
  change Set.range (fun z : Fin n × Fin n × Index n × Index n =>
    diagonalQuad ℚ z.1 z.2.1 z.2.2.1 z.2.2.2) ⊆
      (x.val.asHomogeneousIdeal : Set (MvPolynomial (Index n) ℚ)) ↔ _
  rw [Set.range_subset_iff]
  exact ⟨fun h a b k l => h (a,b,k,l),fun h z => h _ _ _ _⟩

theorem diagonal_fraction (p : Index n) (a b : Fin n) (k l : Index n) :
    Away.mk _ (pivot_mem p) 2 (diagonalQuad ℚ a b k l)
      (by simpa using diagonal_homogeneous a b k l) =
    diagonalTest (degreeZeroCoordinate p) a b k l := by
  rw [ext_iff_val]
  simp only [diagonalTest,diagonalQuad,degreeZeroCoordinate,Away.val_mk,val_sub,val_mul,
    Localization.mk_mul]
  rw [sub_eq_add_neg,sub_eq_add_neg,Localization.neg_mk,Localization.add_mk_self]
  simp [pow_two]


theorem chart_diagonal_quad (i : SchemeChartIndex n)
    (P : PrimeSpectrum (ChartRing i)) (a b : Fin n) (k l : Index n) :
    diagonalQuad ℚ a b k l ∈ (chartMap i P).val.asHomogeneousIdeal ↔
      diagonalTest (fun u => chartPull i (degreeZeroCoordinate (chartFrame i).key u))
        a b k l ∈ P.asIdeal := by
  let p := (chartFrame i).key
  let y := (ambientChartIso p).inv (Spec.map (CommRingCat.ofHom (chartPull i)) P)
  have he := congrArg (fun f : principalPatch (chartDenominator i) ⟶ ambient n => f P)
    (chartPull_ambient i)
  change y.val = (chartMap i P).val at he
  rw [← he,← fraction_mem_chartPrime p y 2 _ (diagonal_homogeneous a b k l),
    diagonal_fraction]
  have hy := congrArg (fun f : Spec (CommRingCat.of (DegreeZero p)) ⟶
      Spec (CommRingCat.of (DegreeZero p)) => f (Spec.map (CommRingCat.ofHom (chartPull i)) P))
    (ambientChartIso p).inv_hom_id
  rw [Scheme.Hom.comp_apply] at hy
  change (ambientChartIso p).hom y = _ at hy
  rw [hy]
  change chartPull i (diagonalTest (degreeZeroCoordinate p) a b k l) ∈ P.asIdeal ↔ _
  simp only [diagonalTest,map_sub,map_mul,p]


def pulledCoord (i : SchemeChartIndex n) (k : Index n) : ChartRing i :=
  chartPull i (degreeZeroCoordinate (chartFrame i).key k)

theorem pulled_slice (i : SchemeChartIndex n) (k : Index n) (a : Fin n) (c : Bool) :
    pulledCoord i (slice k a c) =
      algebraMap _ (ChartRing i) (if c then (chartFrame i).a a else (chartFrame i).b a) *
        pulledCoord i (slice k a ((chartFrame i).key.1 a)) := by
  rw [← chartPull_base]
  apply chartEmbedding_injective i
  simp only [pulledCoord, map_mul,chartEmbedding_coordinate,functionCoordinates,generic_segre]
  let p := (chartFrame i).key
  let u := segre (genericX n) (fun _ => 1) (genericDirections n) p
  have hu : u ≠ 0 := by
    simpa only [u,p,generic_segre] using generic_ne i
  have hs (l : Index n) (b : Bool) : substitute l (.inl a) b = slice l a b := by
    ext j <;> simp [substitute,pack,unpack,slice,Function.update_apply]
  rw [hs]
  simp only [slice_segre]
  rw [show p.1 a = (chartFrame i).key.1 a from rfl]
  have he := slice_segre (genericX n) (fun _ => 1) (genericDirections n) p a (p.1 a)
  rw [show slice p a (p.1 a) = p by simp [slice,Function.update_eq_self]] at he
  change u = _ at he
  dsimp only [p] at he
  change u⁻¹ * _ = (u⁻¹ * _) * (u⁻¹ * _)
  linear_combination (u⁻¹ * (if c then genericX n a else 1) *
    ((∏ j ∈ Finset.univ.erase a, if k.1 j then genericX n j else 1) *
      (genericDirections n).tensor k.2)) *
    (u⁻¹ * he - (inv_mul_cancel₀ hu))


theorem diagonal_chart_iff (i : SchemeChartIndex n) (P : PrimeSpectrum (ChartRing i)) :
    (show Model n from chartMap i P) ∈ diagonalSupport n ↔
      ∀ a b, algebraMap _ (ChartRing i)
        ((chartFrame i).a a * (chartFrame i).b b - (chartFrame i).b a * (chartFrame i).a b) ∈ P.asIdeal := by
  rw [diagonal_mem]
  let p := (chartFrame i).key
  have hp : pulledCoord i p = 1 := by
    apply chartEmbedding_injective i
    rw [pulledCoord,chartEmbedding_coordinate,map_one]
    exact functionCoordinates_pivot _ (chart_key_ne i)
  have hs (a : Fin n) : slice p a (p.1 a) = p := by simp [slice,Function.update_eq_self]
  have ht (a b : Fin n) (k l : Index n) :
      diagonalTest (pulledCoord i) a b k l =
        algebraMap _ (ChartRing i)
          ((chartFrame i).a a * (chartFrame i).b b - (chartFrame i).b a * (chartFrame i).a b) *
          (pulledCoord i (slice k a (p.1 a)) * pulledCoord i (slice l b (p.1 b))) := by
    unfold diagonalTest
    rw [pulled_slice i k a true,pulled_slice i l b false,
      pulled_slice i k a false,pulled_slice i l b true]
    simp only [Bool.false_eq_true,↓reduceIte,map_sub,map_mul,p]
    ring
  constructor
  · intro h a b
    have he := (chart_diagonal_quad i P a b p p).mp (h a b p p)
    change diagonalTest (pulledCoord i) _ _ _ _ ∈ _ at he
    rwa [ht,hs,hs,hp,one_mul,mul_one] at he
  · intro h a b k l
    apply (chart_diagonal_quad i P a b k l).mpr
    change diagonalTest (pulledCoord i) _ _ _ _ ∈ _
    rw [ht]
    exact P.asIdeal.mul_mem_right _ (h a b)


def fullSupport (n : ℕ) : Set (Model n) := boundary n ∪ diagonalSupport n

theorem full_support_closed (n : ℕ) : IsClosed (fullSupport n) :=
  (boundary_closed n).union (diagonal_closed n)

theorem full_chart_test (i : SchemeChartIndex n) (P : PrimeSpectrum (ChartRing i)) :
    (show Model n from chartMap i P) ∈ fullSupport n ↔
      algebraMap _ (ChartRing i) (chartRows i).equation ∈ P.asIdeal ∨
        ∀ a b, algebraMap _ (ChartRing i)
          ((chartFrame i).a a * (chartFrame i).b b - (chartFrame i).b a * (chartFrame i).a b) ∈ P.asIdeal :=
  or_congr (chartMap_boundary i P) (diagonal_chart_iff i P)

theorem down_diagonal (p : Pivot n) {S : Type} [CommRing S]
    (φ : BaseRing n →+* S) (P : PrimeSpectrum S) :
    φ p.chartBoundary.equation ∈ P.asIdeal ∨
      (∀ a b, φ (p.down X a - p.down X b) ∈ P.asIdeal) ↔
    φ (p.chartBoundary.equation * X p.j) ∈ P.asIdeal := by
  have hm : φ p.chartBoundary.equation * φ (X p.j) ∈ P.asIdeal ↔
      φ p.chartBoundary.equation ∈ P.asIdeal ∨ φ (X p.j) ∈ P.asIdeal :=
    ⟨P.isPrime.mem_or_mem,fun h => h.elim (P.asIdeal.mul_mem_right _) (P.asIdeal.mul_mem_left _)⟩
  rw [map_mul,hm]
  constructor
  · rintro (h | hall)
    · exact Or.inl h
    by_cases h : φ p.chartBoundary.equation ∈ P.asIdeal
    · exact Or.inl h
    refine Or.inr ?_
    have hm := hall p.j p.i
    rw [Pivot.down_sub,Pivot.e_j,Pivot.e_i,sub_zero,mul_one,map_mul] at hm
    have he : φ (X p.i * (X p.i - 1)) ∉ P.asIdeal := by
      intro hl
      apply h
      rw [Pivot.chartBoundary_equation,Pivot.boundaryEquation,map_mul]
      exact P.asIdeal.mul_mem_right _ hl
    exact (P.isPrime.mem_or_mem hm).resolve_left he
  · rintro (h | hj)
    · exact Or.inl h
    refine Or.inr fun a b => ?_
    rw [Pivot.down_sub,map_mul,map_mul]
    exact P.asIdeal.mul_mem_right _ (P.asIdeal.mul_mem_left _ hj)


theorem full_chart_equation (i : SchemeChartIndex n) (P : PrimeSpectrum (ChartRing i)) :
    (show Model n from chartMap i P) ∈ fullSupport n ↔
      algebraMap _ (ChartRing i) (fullBoundaryRows i).equation ∈ P.asIdeal := by
  rw [full_chart_test,full_rows_equation]
  rcases i with p | (p | ⟨k,hk⟩)
  · simpa only [chartFrame,Pivot.finiteFrame,chartRows,diagonalEquation,mul_one,one_mul] using
      down_diagonal p (algebraMap _ (ChartRing (.inl p))) P
  · simp only [chartFrame,BaseFrame.flip,Pivot.finiteFrame,chartRows,diagonalEquation,mul_one,one_mul]
    refine Iff.trans (or_congr Iff.rfl ?_) (down_diagonal p (algebraMap _ (ChartRing (.inr (.inl p)))) P)
    exact ⟨fun h a b => h b a,fun h a b => h b a⟩
  · let φ := algebraMap (BaseRing n) (ChartRing (.inr (.inr ⟨k,hk⟩)))
    have hu : IsUnit (φ ((mixedFrame k).linesPivot * (mixedFrame k).minorPivot)) := by
      rw [mixedFrame_pivot]
      exact IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul,IsUnit.mul_iff] at hu
    dsimp only [chartFrame,diagonalEquation]
    rw [mul_one]
    refine or_iff_left ?_
    intro h
    let t := k.2.2.2.2
    have he := h t.1.1 t.1.2
    have hm : φ (mixedFrame k).minorPivot ∈ P.asIdeal := by
      change φ (((mixedFrame k).a t.1.1 * (mixedFrame k).b t.1.2 -
        (mixedFrame k).a t.1.2 * (mixedFrame k).b t.1.1) * _) ∈ P.asIdeal
      rw [map_mul,mul_comm ((mixedFrame k).a t.1.2)]
      exact P.asIdeal.mul_mem_right _ he
    exact P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem hm hu.2)

end SelmerRank.HigherRecord
