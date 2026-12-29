import SelmerRank.HigherDiagonalLog

/-! Isolate the second exceptional divisor from the full boundary.
The pullback of the diagonal also contains the first exceptional divisors. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {n : ℕ}

/-- Removing the old boundary and taking the closure cancels its
nonzerodivisor from the product equation. -/
theorem residual_equation {R : Type} [CommRing R] [IsDomain R] (F y : R)
    (hF : F ≠ 0) (S B : Set (PrimeSpectrum R))
    (hs : ∀ P : PrimeSpectrum R, P ∈ S ↔ F*y ∈ P.asIdeal)
    (hb : ∀ P : PrimeSpectrum R, P ∈ B ↔ F ∈ P.asIdeal)
    (he : PrimeSpectrum.vanishingIdeal S = Ideal.span {F*y}) :
    PrimeSpectrum.vanishingIdeal (S \ B) = Ideal.span {y} := by
  ext a
  rw [PrimeSpectrum.mem_vanishingIdeal,Ideal.mem_span_singleton]
  constructor
  · intro ha
    have hm : F*a ∈ PrimeSpectrum.vanishingIdeal S := by
      apply (PrimeSpectrum.mem_vanishingIdeal _ _).mpr
      intro P hP
      by_cases h : F ∈ P.asIdeal
      · exact P.asIdeal.mul_mem_right _ h
      · exact P.asIdeal.mul_mem_left _ (ha P ⟨hP,fun h' => h ((hb P).mp h')⟩)
    rw [he,Ideal.mem_span_singleton] at hm
    obtain ⟨b,hh⟩ := hm
    exact ⟨b,mul_left_cancel₀ hF (by rw [hh,mul_assoc])⟩
  · rintro ⟨b,rfl⟩ P hP
    have hf := (hs P).mp hP.1
    exact P.asIdeal.mul_mem_right _ ((P.isPrime.mem_or_mem hf).resolve_left
      (fun h => hP.2 ((hb P).mpr h)))

def exceptionalSupport (n : ℕ) : Set (scheme n) :=
  closure ((show Set (scheme n) from fullSupport n) \ (show Set (scheme n) from boundary n))

theorem exceptional_closed (n : ℕ) : IsClosed (exceptionalSupport n) := isClosed_closure


theorem exceptional_chart (i : SchemeChartIndex n) :
    PrimeSpectrum.vanishingIdeal (chartMap i ⁻¹' exceptionalSupport n) =
      Ideal.span {algebraMap _ (ChartRing i) (diagonalEquation i)} := by
  let : IsOpenImmersion (chartMap i) := chartMap_open i
  let : IsDomain (ChartRing i) := Function.Injective.isDomain _ (chartEmbedding_injective i)
  let φ := algebraMap (BaseRing n) (ChartRing i)
  let F := φ (chartRows i).equation
  let y := φ (diagonalEquation i)
  let S := chartMap i ⁻¹' (show Set (scheme n) from fullSupport n)
  let B := chartMap i ⁻¹' (show Set (scheme n) from boundary n)
  have hs (P : PrimeSpectrum (ChartRing i)) : P ∈ S ↔ F*y ∈ P.asIdeal := by
    change _ ↔ φ _ * φ _ ∈ P.asIdeal
    rw [←map_mul,←full_rows_equation]
    exact full_chart_equation i P
  have hb (P : PrimeSpectrum (ChartRing i)) : P ∈ B ↔ F ∈ P.asIdeal := chartMap_boundary i P
  have hn := ((chartRows i).local_equation _ (chartDenominator_ne i) B hb).1
  have he := ((fullBoundaryRows i).local_equation _ (chartDenominator_ne i) S
    (full_chart_equation i)).2
  rw [full_rows_equation,map_mul] at he
  erw [exceptionalSupport,(chartMap i).isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    (chartMap i).continuous,PrimeSpectrum.vanishingIdeal_closure]
  exact residual_equation F y (nonZeroDivisors.ne_zero hn) S B hs hb he

theorem exceptional_chart_mem (i : SchemeChartIndex n) (P : PrimeSpectrum (ChartRing i)) :
    chartMap i P ∈ exceptionalSupport n ↔
      algebraMap _ (ChartRing i) (diagonalEquation i) ∈ P.asIdeal := by
  let S := chartMap i ⁻¹' exceptionalSupport n
  have he : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal S) = S :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure S).trans
      ((exceptional_closed n).preimage (chartMap i).continuous).closure_eq
  change P ∈ S ↔ _
  erw [← he,show PrimeSpectrum.vanishingIdeal S = _ from exceptional_chart i,
    PrimeSpectrum.zeroLocus_span,PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
  rfl


def exceptionalIdeal (n : ℕ) : (scheme n).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨exceptionalSupport n,exceptional_closed n⟩

theorem exceptional_reduced (n : ℕ) : IsReduced (exceptionalIdeal n).subscheme :=
  vanish_reduced (Y := scheme n) ⟨exceptionalSupport n,exceptional_closed n⟩

theorem exceptional_range (n : ℕ) : Set.range (exceptionalIdeal n).subschemeι = exceptionalSupport n :=
  (exceptionalIdeal n).range_subschemeι


private theorem exceptional_reduced_ker {X Y : Scheme.{0}} [IsReduced X] (f : X ⟶ Y) :
    f.ker = Scheme.IdealSheafData.vanishingIdeal f.ker.support := by
  have h : Scheme.IdealSheafData.vanishingIdeal (X := X) ⊤ = ⊥ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot]
  have he : f.ker = Scheme.IdealSheafData.vanishingIdeal (.closure (f '' (⊤ : TopologicalSpace.Closeds X))) := by
    rw [← Scheme.IdealSheafData.map_bot,← h,Scheme.IdealSheafData.map_vanishingIdeal]
  rw [he]
  congr 1

theorem exceptionalIdeal_chart (i : SchemeChartIndex n) :
    (exceptionalIdeal n).comap (chartMap i) =
      Scheme.IdealSheafData.vanishingIdeal
        ⟨(chartMap i) ⁻¹' exceptionalSupport n,(exceptional_closed n).preimage (chartMap i).continuous⟩ := by
  let : IsOpenImmersion (chartMap i) := chartMap_open i
  let : IsReduced (exceptionalIdeal n).subscheme := exceptional_reduced n
  let f := pullback.fst (chartMap i) (exceptionalIdeal n).subschemeι
  let g := pullback.snd (chartMap i) (exceptionalIdeal n).subschemeι
  let : IsOpenImmersion g := MorphismProperty.of_isPullback (IsPullback.of_hasPullback
    (chartMap i) (exceptionalIdeal n).subschemeι) (chartMap_open i)
  let : IsReduced (pullback (chartMap i) (exceptionalIdeal n).subschemeι) := isReduced_of_isOpenImmersion g
  change f.ker = _
  rw [exceptional_reduced_ker f]
  congr 1
  apply TopologicalSpace.Closeds.ext
  have : QuasiCompact f := inferInstance
  rw [Scheme.Hom.support_ker]
  change closure (Set.range ⇑(pullback.fst (chartMap i) (exceptionalIdeal n).subschemeι)) = _
  rw [Scheme.Pullback.range_fst,exceptional_range]
  exact ((exceptional_closed n).preimage (chartMap i).continuous).closure_eq

def exceptionalSection (i : SchemeChartIndex n) : Γ(principalPatch (chartDenominator i), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (ChartRing i))).inv.hom
    (algebraMap _ (ChartRing i) (diagonalEquation i))

theorem exceptionalIdeal_chartTop (i : SchemeChartIndex n) :
    let U := (⟨⊤,isAffineOpen_top (principalPatch (chartDenominator i))⟩ :
      (principalPatch (chartDenominator i)).affineOpens)
    ((exceptionalIdeal n).comap (chartMap i)).ideal U = Ideal.span {exceptionalSection i} := by
  intro U
  rw [exceptionalIdeal_chart,Scheme.IdealSheafData.vanishingIdeal_ideal]
  let R := CommRingCat.of (ChartRing i)
  let e := Scheme.ΓSpecIso R
  let a : R := algebraMap _ (ChartRing i) (diagonalEquation i)
  have he := exceptional_chart i
  change PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (chartMap i) ⁻¹' exceptionalSupport n) =
    Ideal.span {e.inv.hom a}
  have hU : U.2.fromSpec = Spec.map e.inv := by
    change (isAffineOpen_top (Spec R)).fromSpec = _
    rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv]
  rw [hU]
  ext b
  rw [PrimeSpectrum.mem_vanishingIdeal,Ideal.mem_span_singleton]
  constructor
  · intro hb
    have hv : e.hom.hom b ∈ PrimeSpectrum.vanishingIdeal ((chartMap i) ⁻¹' exceptionalSupport n) := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro x hx
      have h' := hb (Spec.map e.hom x) (by
        change chartMap i (Spec.map e.inv (Spec.map e.hom x)) ∈ exceptionalSupport n
        have heq : Spec.map e.hom ≫ Spec.map e.inv = 𝟙 (Spec R) := by
          rw [← Spec.map_comp,e.inv_hom_id,Spec.map_id]
        have hh : Spec.map e.inv (Spec.map e.hom x) = x :=
          congrArg (fun f : Spec R ⟶ Spec R => f x) heq
        exact hh.symm ▸ hx)
      exact h'
    have hdiv : a ∣ e.hom.hom b := Ideal.mem_span_singleton.mp (he ▸ hv)
    obtain ⟨c,hc⟩ := hdiv
    refine ⟨e.inv.hom c,?_⟩
    have hid : e.inv.hom (e.hom.hom b) = b :=
      congrArg (fun f : Γ(Spec R, ⊤) ⟶ Γ(Spec R, ⊤) => f.hom b) e.hom_inv_id
    exact hid ▸ ((congrArg e.inv.hom hc).trans (map_mul _ _ _))
  · rintro ⟨c,rfl⟩ x hx
    have hc := (PrimeSpectrum.mem_vanishingIdeal _ _).mp
      (he.symm ▸ Ideal.mem_span_singleton_self a) (Spec.map e.inv x) hx
    exact x.asIdeal.mul_mem_right c hc


theorem full_chart_product (i : SchemeChartIndex n) :
    let U := (⟨⊤,isAffineOpen_top (principalPatch (chartDenominator i))⟩ :
      (principalPatch (chartDenominator i)).affineOpens)
    ((fullIdeal n).comap (chartMap i)).ideal U =
      ((boundaryIdeal n).comap (chartMap i)).ideal U *
        ((exceptionalIdeal n).comap (chartMap i)).ideal U := by
  intro U
  rw [fullIdeal_chartTop,boundaryIdeal_chartTop,exceptionalIdeal_chartTop,
    Ideal.span_singleton_mul_span_singleton]
  unfold fullChartSection chartBoundarySection exceptionalSection
  rw [full_rows_equation,map_mul,map_mul]

private theorem recover_product {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (I J L : Ideal B) (h : I.comap f = J.comap f * L.comap f) :
    I = J * L := by
  have he := congrArg (Ideal.map f) h
  rw [Ideal.map_mul,Ideal.map_comap_of_surjective (f := f) hf,Ideal.map_comap_of_surjective (f := f) hf,
    Ideal.map_comap_of_surjective (f := f) hf] at he
  exact he

theorem full_ideal_product (n : ℕ) [NeZero n] :
    fullIdeal n = boundaryIdeal n * exceptionalIdeal n := by
  let : ∀ i : SchemeChartIndex n, IsOpenImmersion (chartMap i) := chartMap_open
  let U (i : SchemeChartIndex n) : (principalPatch (chartDenominator i)).affineOpens :=
    ⟨⊤,isAffineOpen_top _⟩
  let V (i : SchemeChartIndex n) : (scheme n).affineOpens :=
    ⟨_,(U i).2.image_of_isOpenImmersion (chartMap i)⟩
  have hv (i : SchemeChartIndex n) : (V i).1 = schemeChart n i := by
    apply TopologicalSpace.Opens.ext
    change chartMap i '' Set.univ = _
    rw [Set.image_univ,chartMap_range]
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top V (by simp_rw [hv]; exact schemeChart_cover n)
  intro i
  have he := full_chart_product i
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at he
  let e := ((chartMap i).appIso ⊤).symm.commRingCatIsoToRingEquiv
  exact recover_product e.toRingHom e.surjective _ _ _ he

end SelmerRank.HigherRecord
