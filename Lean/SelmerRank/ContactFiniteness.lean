import SelmerRank.ContactExtension

/-! Finiteness of contacts over a number field. Intersect the closure
of the point with the boundary on the proper model, then project to Spec ℤ.
The resulting closed set misses the generic point. -/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
open Conductor.Diagonal Conductor.Diagonal.Graph

private theorem range_of_cartesian {P X Y Z : Scheme.{0}} {i : P ⟶ X} {j : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback i j f g) :
    Set.range i = f ⁻¹' Set.range g := by
  rw [← Scheme.Pullback.range_fst,← h.isoPullback_hom_fst]
  let e := h.isoPullback
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨e.hom p,rfl⟩
  · rintro ⟨p,rfl⟩
    refine ⟨e.inv p,?_⟩
    change (e.inv ≫ e.hom ≫ Limits.pullback.fst f g) p = _
    rw [Iso.inv_hom_id_assoc]

variable {F : Type} [Field F] [NumberField F] {X : Scheme.{0}} {π : X ⟶ rationalBase}
    {D : X.IdealSheafData}

theorem fieldPoint_range_closed (M : Vojta.Model π D) (x : fieldBase F ⟶ X) :
    IsClosed (Set.range x) := by
  have he : x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℚ F)) := by
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
  let : AlgebraicGeometry.IsFinite (x ≫ π) := by
    rw [he,IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite ℚ F)
  let : IsProper π := MorphismProperty.of_isPullback M.fibre M.proper
  let : IsProper x := IsProper.of_comp x π
  exact x.isClosedMap.isClosed_range

/-- The bad rational primes lie in a closed set missing the generic point. -/
theorem fieldModelHit_closed_support (M : Vojta.Model π D) (x : fieldBase F ⟶ X)
    (hx : x (IsLocalRing.closedPoint F) ∉ Set.range D.subschemeι) :
    ∃ S : Set integerBase, IsClosed S ∧ genericBase (IsLocalRing.closedPoint ℚ) ∉ S ∧
      ∀ v : FinitePrime F, fieldModelHit M x v →
        Spec.map (CommRingCat.ofHom (Int.castRingHom (PrimeValuationRing v)))
          (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈ S := by
  let : IsProper M.base := M.proper
  let : IsPreimmersion genericBase := by
    change IsPreimmersion (Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ)))
    rw [RingHom.ext_int (Int.castRingHom ℚ) (algebraMap ℤ ℚ)]
    exact IsPreimmersion.of_isLocalization (nonZeroDivisors ℤ)
  let : IsPreimmersion M.generic := MorphismProperty.of_isPullback M.fibre.flip
    (inferInstance : IsPreimmersion genericBase)
  let T := closure (M.generic '' Set.range x) ∩ closure (M.generic '' Set.range D.subschemeι)
  refine ⟨M.base '' T,M.base.isClosedMap _ (isClosed_closure.inter isClosed_closure),?_,?_⟩
  · rintro ⟨p,⟨hp,hb⟩,he⟩
    have hg : p ∈ Set.range M.generic := by
      rw [range_of_cartesian M.fibre]
      exact ⟨_,he.symm⟩
    obtain ⟨q,rfl⟩ := hg
    have hq : q ∈ closure (Set.range x) := by
      rw [M.generic.isEmbedding.closure_eq_preimage_closure_image]
      exact hp
    rw [(fieldPoint_range_closed M x).closure_eq] at hq
    obtain ⟨a,rfl⟩ := hq
    have hd : x a ∈ closure (Set.range D.subschemeι) := by
      rw [M.generic.isEmbedding.closure_eq_preimage_closure_image]
      exact hb
    rw [D.subschemeι.isClosedMap.isClosed_range.closure_eq] at hd
    rw [Subsingleton.elim a (IsLocalRing.closedPoint F)] at hd
    exact hx hd
  · rintro v ⟨s,hs,hit⟩
    have hb : s ≫ M.base = Spec.map (CommRingCat.ofHom (Int.castRingHom (PrimeValuationRing v))) := by
      apply Spec.preimage_injective
      exact CommRingCat.hom_ext (RingHom.ext_int _ _)
    rw [← hb]
    refine ⟨_,⟨?_,hit⟩,rfl⟩
    let a := IsLocalRing.closedPoint F
    apply ((IsLocalRing.specializes_closedPoint (localGraphGeneric v a)).map
      s.continuous).mem_closed isClosed_closure
    apply subset_closure
    exact ⟨x a,⟨a,rfl⟩,congrArg (fun f : fieldBase F ⟶ M.space => f a) hs.symm⟩

theorem contactFinite_proved : ContactFinite := by
  intro F _ _ X π D M x hx
  obtain ⟨S,hS,hg,hh⟩ := fieldModelHit_closed_support M x hx
  obtain ⟨I,hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus (R:=ℤ) S).mp hS
  rw [hI] at hg
  let z : PrimeSpectrum ℤ := genericBase (IsLocalRing.closedPoint ℚ)
  have hnsub : ¬ I ⊆ (z.asIdeal : Set ℤ) :=
    fun hi => hg ((PrimeSpectrum.mem_zeroLocus z I).mpr hi)
  obtain ⟨n,hn,hne⟩ := Set.not_subset.mp hnsub
  have hn0 : n ≠ 0 := by
    intro hz
    exact hne (show n ∈ z.asIdeal by rw [hz]; exact Ideal.zero_mem _)
  have hnF : (n:F) ≠ 0 := by exact_mod_cast hn0
  apply (coeffSupport (n:F)).finite_toSet.subset
  intro v hv
  have hp := hh v hv
  rw [hI] at hp
  let y : PrimeSpectrum ℤ := PrimeSpectrum.comap (Int.castRingHom (PrimeValuationRing v))
    (IsLocalRing.closedPoint (PrimeValuationRing v))
  have hmem : (n : PrimeValuationRing v) ∈ IsLocalRing.maximalIdeal (PrimeValuationRing v) :=
    (PrimeSpectrum.mem_zeroLocus y I).mp hp hn
  rw [(v.valuation F).mem_maximalIdeal_iff] at hmem
  apply (mem_coeffSupport _ _).mpr
  apply (valuation_ne_one_iff_order_ne_zero v hnF).mp
  exact ne_of_lt (by simpa using hmem)

theorem fixedExtension_of_presentation (hp : ClosedPointPresentation F) :
    OpenAITheoremAForFixedExtension F :=
  fixedExtension_of_closedPoints hp (relativeContactBound_of_contactFinite contactFinite_proved)

end SelmerRank
